(*            (shared C5               , rules                ):                                ,                 11-15 text                             (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* DRAFT of the both twin (b3, seat of             ): NOT BUILT, NOT REVIEWED. Made by                   from the ASan template                   (md5         ) with the patch list                             (10 patches). in() serving inside TABLE's order loop, composed over the both IbA_Tab3a / Tab9a / Tab14a: olre is on the both registers (x25, x21, x20, x27, x18, x19) with cells 376 / 328; ol_step_e gets x17, x28 and x6 from the both tab_or_byte (it takes x9, x27 and frame cell 472); tab_in_keeps and tab_res_O differ by the two cell numbers. olre is RE-STATED. The header's words are the template's and STALE. *)
(* ZIB_A, arm group TABLE (       ,           ): the ASan twin of                's ol_step_e and IbA_Tab14p: in()
   serves inside TABLE's order loop (tab_res_O). in() (IbInS6a.in_served_call) keeps every register but a0 / a2 .. a7,
   so at its return (+0x634) the count is in a0 and have's register s5 is stale (olre); IbA_Tab3a.tab_or_byte takes
   the first byte and sets s5 = a0 - 1, then the trip goes on (ol_step_e). The model reruns back_table_am from its
   start; IbA_TabM4a.tab_rerun_O brings the rerun to the trip that asked, with in()'s bytes unread (wl' here). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbFp6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_TabFp.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState Inftrees InftreesCoverage
  InflateFast InflateArms InfBack.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require DAUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowE1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowSym.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S Require Import InflMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require ZArmsGen.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require IbA_Sto6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbLib6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbMem6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbPull6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbMono6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbIn6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbInS6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_Tab0a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_TabMa. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_TabM2a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_TabM3a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_TabM5a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_Tab10a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_Tab1a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_Tab2a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_Tab3a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_Tab4a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_Tab5a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_Tab6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_Tab8a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_Tab9a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_Tab11a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_Tab12a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_TabIa. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_FrSa. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_Tab13a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_Tab14a.
Import ListNotations.
Local Open Scope Z_scope.
#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Strategy opaque [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Inftrees.inflate_table].

(* the unread input as a list *)
Lemma tab_rest_nth : forall w j, 0 <= j < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_have (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r w) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ic_input (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_c w)) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_next (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r w) + j) = nth (Z.to_nat j) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.rest_in w) 0.
Proof.
  intros w j Hj. unfold rest_in, arr_slice. rewrite arr_slice_nat_nth by lia. f_equal. lia.
Qed.

(* g-residue's IbA_Sto12a: a store ib_mframe lets change, by its disjunct *)
Local Ltac pickr k :=
  lazymatch k with
  | 0 => left | 1 => right; left | 2 => right; right; left | 3 => do 3 right; left | 4 => do 4 right; left
  | 5 => do 5 right; left | 6 => do 6 right; left | 7 => do 7 right
  end.
Local Ltac mfr k :=
  apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_Sto6a.ib_mframe_w; rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.length_Z_to_le_bytes; [lia | lia | intros ? ?; pickr k; try unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.IB_CSTK; lia].
(* tb_zl / tb_len: IbA_Tab9a's *)

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

Section Res.
  Variable v : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.ibcv.
  Hypothesis C : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.ibctx v.
  Variable RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint.
  Hypothesis FP : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbFp6a.IBFP v RNG.
  Local Abbreviation FA := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.fa_of (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.bc_sp v)).
  Local Abbreviation S := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.bc_S v).
  Local Abbreviation CP := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.bc_CP v).
  Local Abbreviation NF := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.bc_NF v).
  Local Abbreviation CSP := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.bc_CSP v).
  Local Abbreviation INP := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.bc_INP v).

  (** in()'s return in the order loop (BOTH: + 0x654): a0 = the input count, have's register stale; t1, a7 and t3
      are lost at the call (the return leg sets them again: IbA_Tab3a.tab_or_byte); s11 = x27 holds have's shadow
      address; the rest as olr *)
  Definition olre (bx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.ibst) (I0 : Z) (R : bvmap 5 word) (M : word -> option byte) : Prop :=
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.IBMEM v bx I0 M /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.IBFIX v R
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 25 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_hold (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w bx))) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 21 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_bits (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w bx)))
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_have (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w bx))) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_Tab9a.tcells v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_s (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w bx)) M
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (FA + 376) 8 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_left (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w bx))) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_Tab9a.tfr v M /\ 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_left (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w bx)) < 2 ^ 63
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (FA + 328) 8 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.bc_W v + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_put (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w bx)))
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 20 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ((S + 144) / 2 ^ 3 + 2147450880) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 27 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ((S + 156) / 2 ^ 3 + 2147450880)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 18 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.IB_ORDER /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 19 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (Z.shiftr (S + 120) 3)
    /\ 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_have (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_s (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w bx)) < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_ncode (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_s (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w bx)) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_ncode (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_s (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w bx)) <= 19
    /\ 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_bits (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w bx)) < 64 /\ 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_hold (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w bx)) < 2 ^ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_bits (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w bx))
    /\ (forall j, 0 <= j < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_have (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w bx)) ->
          0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ic_input (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_c (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w bx))) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_next (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w bx)) + j) < 256).

  (** in() served n > 0 bytes in the order loop: the first byte (s5 = n - 1), then the trip *)
  Lemma ol_step_e : forall (bx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.ibst) (I0 : Z) (R : bvmap 5 word) (M : word -> option byte),
    olre bx I0 R M -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_bits (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w bx)) < 3 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_have (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w bx)) <> 0 ->
    exists R1 M1 pc, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_Tab3a.tab_OR) M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw pc) M1 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
      /\ pc = (if OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_have (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_s (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w bx)) + 1 <? OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_ncode (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_s (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w bx)) then OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_Tab2a.tab_O else OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_Tab3a.tab_X)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.ib_mframe v M M1
      /\ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_have (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_s (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w bx)) + 1 < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_ncode (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_s (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w bx)) ->
          OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_Tab9a.olr v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.bset_w bx (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_TabMa.ll1_w (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbMem6a.pull1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w bx)))) I0 R1 M1)
      /\ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_have (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_s (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w bx)) + 1 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_ncode (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_s (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w bx)) ->
          OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_Tab9a.olx v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.bset_w bx (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_TabMa.ll1_w (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbMem6a.pull1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w bx)))) I0 R1 M1).
  Proof using C FP.
    fp_ctx v C RNG FP.
    intros bx I0 R M HO B3 H1.
    pose proof HO as (HM & HF & V26 & V18 & G10 & HT & CL & TF & Hlf & CPc & G19 & G22 & G25 & G27 & Hh & Hnc & Hb
                      & Hho & Hin).
    pose proof (bx_sp v C) as (Csp1 & Csp2 & Csp3 & Csp4). pose proof (bx_S v C) as (CS1 & CS2 & CS3).
    pose proof (bx_NF v C) as (CN1 & CN2 & CN3).
    pose proof (bx_am v C) as (Am_C & Am_F & Am_N & Am_Z & Am_S & _).
    pose proof (fa_of_bounds (bc_sp v)) as (Fa1 & Fa2). pose proof (bx_d_fN v C) as DfN. unfold IB_SAVE, IB_NFR in *.
    assert (DSN : S + 7176 <= NF \/ NF + 64 <= S).
    { assert (P : forall x, S <= x < S + 7176 -> ~ (NF <= x < NF + 64)).
      { intros x Hx. pose proof (proj2 (proj2 (bx_d_sS v C x Hx))) as H. unfold IB_NFR in H. lia. }
      pose proof (ptw_iv S 7176 NF 64 ltac:(lia) ltac:(lia) P). lia. }
    pose proof HF as (F2 & F8 & F9 & F23 & F3 & F4).
    pose proof HT as (T128 & T132 & T136 & T140).
    destruct (tab_in_rng v C RNG FP bx I0 M HM H1) as (P & L & FpP & FpPs & HP0 & HPp & HL & HPL & Hx & Hxe & HL31 & AmP & DPN & Zp).
    (* BOTH (b3): the return leg reads frame 472 and restores t1 from s11 (T1 = have's shadow address) *)
    pose proof (bm_fr _ _ _ _ HM) as Hfr.
    assert (S47 : S + 7176 <= 2 ^ 47) by (clear - Am_S; unfold amem_rng, SHB, HIGHMEM_LO in Am_S; lia).
    assert (B156 : 0 <= (S + 156) / 2 ^ 3 + 2147450880 < 2 ^ 64).
    { assert (0 <= (S + 156) / 2 ^ 3) by (apply Z.div_pos; lia).
      assert ((S + 156) / 2 ^ 3 < 2 ^ 47) by (apply Z.div_lt_upper_bound; lia). lia. }
    pose proof (bm_inrng _ _ _ _ HM) as (Hv0 & _).
    assert (Hh31 : ir_have (w_r (b_w bx)) < 2 ^ 31) by lia.
    pose proof (bm_in _ _ _ _ HM) as Min. pose proof (Min 0 ltac:(lia)) as Cby. cbv beta in Cby.
    rewrite Z.mul_0_r, !Z.add_0_r in Cby.
    pose proof (Hin 0 ltac:(lia)) as Hby. rewrite Z.add_0_r in Hby.
    assert (WN : forall y : word, NF + 32 <= bv_unsigned y < NF + 40 -> M y <> None)
      by (intros y Hy; apply (bm_map_N _ _ _ _ HM); unfold IB_NFR; lia).
    destruct (tab_or_byte M R NF (I0 + ir_next (w_r (b_w bx))) (ir_hold (w_r (b_w bx))) (ir_bits (w_r (b_w bx)))
                (arr_get (ic_input (w_c (b_w bx))) (ir_next (w_r (b_w bx)))) P L
                F23 V26 V18 ltac:(lia) Hho ltac:(lia) Hby HP0 HL HPL Hx ltac:(lia) AmP Am_N DPN Zp (bm_next _ _ _ _ HM) Cby WN
                RNG FpN FpP FpPs FA ((S + 156) / 2 ^ 3 + 2147450880) (ir_have (w_r (b_w bx))) F9 G22 G10
                ltac:(lia) B156 ltac:(tb_fs) FpF ltac:(lia))
      as (R0 & MS0 & R0_26 & R0_18 & R0_21 & R0_17 & R0_28 & R0_6 & FR0).
    destruct (pull1_vals (b_w bx) ltac:(lia) Hho Hby ltac:(lia)) as (Ph & Pb & Pv & Ph2).
    pose proof (ibmem_pull1 v C bx I0 M HM ltac:(lia)) as HMp.
    assert (HOp : olr v (bset_w bx (pull1 (b_w bx))) I0 R0
                    (wbytes M (zw (NF + 32)) (Z_to_le_bytes 8 (I0 + ir_next (w_r (b_w bx)) + 1)))).
    { unfold olr. rewrite b_w_bset.
      change (w_s (pull1 (b_w bx))) with (w_s (b_w bx)).
      change (ir_left (w_r (pull1 (b_w bx)))) with (ir_left (w_r (b_w bx))).
      split; [exact HMp|]. split; [unfold IBFIX; rewrite !FR0 by reflexivity; exact HF|].
      split; [unfold IBVARS3; rewrite Ph, Pb, Pv; split; [exact R0_26|]; split; [exact R0_18 | exact R0_21]|].
      split.
      { unfold tcells.
        split; [apply cell_write_other; [exact T128 | ..]; tb_len|].
        split; [apply cell_write_other; [exact T132 | ..]; tb_len|].
        split; [apply cell_write_other; [exact T136 | ..]; tb_len|].
        apply cell_write_other; [exact T140 | ..]; tb_len. }
      split; [apply cell_write_other; [exact CL | ..]; tb_len|].
      split; [apply tfr_w; [exact C | exact TF | tb_len ..]|]. split; [exact Hlf|].
      split; [apply cell_write_other; [exact CPc | ..]; tb_len|].
      split; [rewrite FR0 by reflexivity; exact G19|]. split; [exact R0_6|].
      split; [rewrite FR0 by reflexivity; exact G25|]. split; [rewrite FR0 by reflexivity; exact G27|].
      split; [rewrite FR0 by reflexivity; exact G22|]. split; [exact R0_17|]. split; [exact R0_28|].
      split; [exact Hh|]. split; [exact Hnc|]. split; [rewrite Pb; lia|]. split; [exact Ph2|].
      intros j Hj. rewrite Pv in Hj. unfold pull1. cbn [w_c w_r wset_r ir_next].
      replace (ir_next (w_r (b_w bx)) + 1 + j) with (ir_next (w_r (b_w bx)) + (1 + j)) by lia. apply Hin. lia. }
    destruct (ol_body v C RNG FP _ I0 R0 _ HOp ltac:(rewrite b_w_bset, Pb; lia)) as (R1 & M1 & pc & MS1 & Epc & MF1 & Pr & Px).
    rewrite !b_w_bset, !bset_w_twice in Pr, Px. rewrite b_w_bset in Epc.
    change (w_s (pull1 (b_w bx))) with (w_s (b_w bx)) in Epc, Pr, Px.
    exists R1, M1, pc. split; [exact (mstepsF_trans s6a_segs RNG _ _ _ MS0 MS1)|]. split; [exact Epc|].
    split; [eapply (ib_mframe_trans v); [| exact MF1]; mfr 1|]. split; [exact Pr | exact Px].
  Qed.

  (** what in()'s served writes (its ra slot on the callees' stack, the ctx's served flag, next) keep: TABLE's state
      cells, left's frame slot, the frame temporaries; and the writes are in ib_mframe's ranges *)
  Lemma tab_in_keeps : forall (M : word -> option byte) (s : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.inflate_state) (lf pt rav : Z),
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_Tab9a.tcells v s M -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (FA + 376) 8 lf -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_Tab9a.tfr v M -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (FA + 328) 8 pt ->
    let M3 := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes M (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (CSP - 8)) (Z_to_le_bytes 8 rav)) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (CP + 12)) (Z_to_le_bytes 4 1))
                     (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (NF + 32)) (Z_to_le_bytes 8 INP) in
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_Tab9a.tcells v s M3 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M3 (FA + 376) 8 lf /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_Tab9a.tfr v M3 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M3 (FA + 328) 8 pt
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.ib_mframe v M M3.
  Proof using C.
    intros M s lf pt rav (T128 & T132 & T136 & T140) CL TF CPt M3.
    pose proof (bx_sp v C) as (Csp1 & Csp2 & Csp3 & Csp4). pose proof (bx_CP v C) as (CC1 & CC2 & CC3).
    pose proof (bx_NF v C) as (CNF1 & CNF2 & CNF3). pose proof (bx_CSP v C) as (CC'1 & CC'2 & CC'3).
    pose proof (bx_S v C) as (CS1 & CS2 & CS3).
    pose proof (bx_am v C) as (Am_C & Am_F & Am_N & Am_Z & Am_S & Am_P & _).
    pose proof (fa_of_bounds (bc_sp v)) as (Fa1 & Fa2).
    pose proof (bx_d_fN v C) as DfN. pose proof (bx_d_fC v C) as DfC. pose proof (bx_d_SC v C) as DSC.
    unfold IB_SAVE, IB_NFR, IB_CSTK in *.
    assert (S47 : S + 7176 <= 2 ^ 47) by (clear - Am_S; unfold amem_rng, SHB, HIGHMEM_LO in Am_S; lia).
    assert (DFC : CP + 48 <= FA \/ bc_sp v <= CP).
    { assert (P : forall x, CP <= x < CP + 48 -> ~ (FA <= x < FA + (bc_sp v - FA))).
      { intros x Hx. pose proof (proj1 (proj2 (bx_d_sC v C x Hx))) as H. lia. }
      pose proof (ptw_iv CP 48 FA (bc_sp v - FA) ltac:(lia) ltac:(lia) P). lia. }
    assert (DSS : S + 7176 <= CSP - 16384 \/ CSP <= S).
    { assert (P : forall x, S <= x < S + 7176 -> ~ (CSP - 16384 <= x < CSP - 16384 + 16384)).
      { intros x Hx. pose proof (proj1 (bx_d_sS v C x Hx)) as H. unfold IB_CSTK in H. lia. }
      pose proof (ptw_iv S 7176 (CSP - 16384) 16384 ltac:(lia) ltac:(lia) P). lia. }
    assert (DSN : S + 7176 <= NF \/ NF + 64 <= S).
    { assert (P : forall x, S <= x < S + 7176 -> ~ (NF <= x < NF + 64)).
      { intros x Hx. pose proof (proj2 (proj2 (bx_d_sS v C x Hx))) as H. unfold IB_NFR in H. lia. }
      pose proof (ptw_iv S 7176 NF 64 ltac:(lia) ltac:(lia) P). lia. }
    assert (Hcp : CP + 48 <= 2 ^ 47) by (clear - Am_P; unfold amem_rng, SHB, HIGHMEM_LO in Am_P; lia).
    assert (Hnf : NF + 64 <= 2 ^ 47) by (clear - Am_N; unfold amem_rng, SHB, HIGHMEM_LO in Am_N; lia).
    split; [|split; [|split; [|split]]].
    - unfold tcells, M3.
      split; [apply cell_write_other; [apply cell_write_other; [apply cell_write_other; [exact T128| ..]| ..]| ..]; tb_len|].
      split; [apply cell_write_other; [apply cell_write_other; [apply cell_write_other; [exact T132| ..]| ..]| ..]; tb_len|].
      split; [apply cell_write_other; [apply cell_write_other; [apply cell_write_other; [exact T136| ..]| ..]| ..]; tb_len|].
      apply cell_write_other; [apply cell_write_other; [apply cell_write_other; [exact T140| ..]| ..]| ..]; tb_len.
    - unfold M3.
      apply cell_write_other; [apply cell_write_other; [apply cell_write_other; [exact CL | ..] | ..] | ..]; tb_len.
    - unfold M3. apply tfr_w; [exact C | apply tfr_w; [exact C | apply tfr_w; [exact C | exact TF | ..] | ..] | ..];
        tb_len.
    - unfold M3.
      apply cell_write_other; [apply cell_write_other; [apply cell_write_other; [exact CPt | ..] | ..] | ..]; tb_len.
    - unfold M3.
      apply (ib_mframe_trans v _ (wbytes (wbytes M (zw (CSP - 8)) (Z_to_le_bytes 8 rav)) (zw (CP + 12))
                                         (Z_to_le_bytes 4 1)) _); [|mfr 1].
      apply (ib_mframe_trans v _ (wbytes M (zw (CSP - 8)) (Z_to_le_bytes 8 rav)) _); [mfr 2 | mfr 5].
  Qed.
End Res.

Section ResO.
  Variable v : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.ibcv.
  Hypothesis C : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.ibctx v.
  Variable RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint.
  Hypothesis FP : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbFp6a.IBFP v RNG.
  Variable HP : (word -> option byte) -> Prop.
  Hypothesis HP_mf : forall M M', HP M -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.ib_mframe v M M' -> HP M'.
  Context {SCR : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.franges}.
  Hypothesis ITC : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_TabIa.itcall_ib v HP RNG SCR.
  Local Abbreviation FA := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.fa_of (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.bc_sp v)).
  Local Abbreviation CP := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.bc_CP v).
  Local Abbreviation NF := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.bc_NF v).
  Local Abbreviation CSP := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.bc_CSP v).
  Local Abbreviation INP := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.bc_INP v).

  (** in() serves bs at the order loop's call: the C takes the first byte and goes on with the trip that asked; the
      rerun's state wl' is that trip with in()'s bytes unread. From in()'s entry to tab_from_O's three ends. *)
  Lemma tab_res_O : forall (b : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.ibst) (wl wl' : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iw) (I0 : Z) (R : bvmap 5 word) (M : word -> option byte)
                           (bs : list Z) (k : nat),
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_Tab9a.oll v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.bset_w b wl) I0 R M -> HP M -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_i b = (false, bs) -> bs <> [] -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbMono6a.xrel bs wl wl' ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_ncode (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_s wl) - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_have (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_s wl) <= Z.of_nat (Datatypes.S k) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_mode (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_s wl) = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.TABLE -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_TabM3a.lens7 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_s wl) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_len (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_lens (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_s wl)) = 320 ->
    257 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_nlen (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_s wl) <= 286 -> 1 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_ndist (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_s wl) <= 30 ->
    (forall j, 0 <= j < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zlength bs -> 0 <= nth (Z.to_nat j) bs 0 < 256) ->
    match OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.abind (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateArms.lenlens_while1 (Datatypes.S k)) (fun _ => OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_TabMa.tab_z) wl' with
    | OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ARun true w1 => exists R1 M1 I1, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_ib_in) M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_Tab6a.tab_L) M1 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
        /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_FrSa.ib_mframeS v SCR M M1 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_Tab13a.clr v HP (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.mkB w1 (true, bs) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_o b)) I1 R1 M1
    | OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ARun false w1 => exists R1 M1 I1, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_ib_in) M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
                                                         (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.pcb_disp) M1 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
        /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_FrSa.ib_mframeS v SCR M M1 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.IBMEM v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.mkB w1 (true, bs) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_o b)) I1 M1 /\ HP M1 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.IBHEAD v w1 R1 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.IBVARS v w1 R1
        /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M1 (FA + 376) 8 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_left (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r w1))
    | OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ALeave w1 => exists R1 M1 I1, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_ib_in) M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
                                                     (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_ib_in) M1 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
        /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.ib_mframe v M M1 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_Tab9a.oll v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.mkB w1 (true, bs) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_o b)) I1 R1 M1 /\ HP M1
    | OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ARet _ _ => False
    end.
  Proof using C FP HP_mf ITC.
    fp_ctx v C RNG FP.
    intros b wl wl' I0 R M bs k HL HPM Hbi Hne X Hk Hmode L7 Ll Hnl Hnd Hbytes.
    destruct HL as (HM & HF & HT & CL & TF & Hlf & CPl & Hh & Hnc & H0 & Hb & Hho & G26 & G18 & G10 & G11 & G1 & G19
                    & G22 & G25 & G27).
    cbn [b_w bset_w] in HT, CL, Hlf, CPl, Hh, Hnc, H0, Hb, Hho, G26, G18.
    pose proof HF as (F2 & F8 & F9 & F23 & F3 & F4).
    (* the rerun's state against the C's *)
    destruct X as (Ew & Er & Hh0 & Hh2).
    assert (Rl : rest_in wl = []) by (unfold rest_in; rewrite H0; reflexivity).
    rewrite Rl in Er. cbn [app] in Er.
    assert (Hhv' : ir_have (w_r wl') = zlength bs).
    { pose proof (rest_in_len wl' (proj1 Hh2)) as P. rewrite Er in P. lia. }
    assert (Es : w_s wl' = w_s wl) by exact (erase_s _ _ Ew).
    assert (Ehold : ir_hold (w_r wl') = ir_hold (w_r wl)) by exact (erase_hold _ _ Ew).
    assert (Ebits : ir_bits (w_r wl') = ir_bits (w_r wl)) by exact (erase_bits _ _ Ew).
    assert (Eleft : ir_left (w_r wl') = ir_left (w_r wl)) by exact (erase_left _ _ Ew).
    assert (Eput : ir_put (w_r wl') = ir_put (w_r wl)) by exact (erase_put _ _ Ew).
    (* in() serves bs *)
    destruct bs as [|x bs']; [contradiction|].
    assert (L1 : 1 <= zlength (x :: bs')) by (unfold zlength; cbn [length]; lia).
    assert (RET : ret_ok (zw tab_OR)) by (unfold tab_OR, ret_ok, v_jalr, jalr_tgtZ; apply bv_eq; vm_compute; reflexivity).
    destruct (in_served_call v C RNG FP tab_OR (bset_w b wl) I0 R M (x :: bs') RET HM F2 G10 G11 G1
                ltac:(cbn [b_i bset_w]; exact Hbi) ltac:(discriminate))
      as (R2 & MS2 & R2_10 & FR2).
    destruct (tab_in_keeps v C M (w_s wl) (ir_left (w_r wl)) (bc_W v + ir_put (w_r wl)) (bv_unsigned (zw tab_OR))
                HT CL TF CPl)
      as (HT3 & CL3 & TF3 & CP3 & MF2).
    set (M3 := wbytes (wbytes (wbytes M (zw (CSP - 8)) (Z_to_le_bytes 8 (bv_unsigned (zw tab_OR))))
                              (zw (CP + 12)) (Z_to_le_bytes 4 1)) (zw (NF + 32)) (Z_to_le_bytes 8 INP)) in *.
    pose proof (ibmem_pull v (bset_w b wl) I0 M (x :: bs') (bv_unsigned (zw tab_OR)) C HM H0
                  ltac:(cbn [b_i bset_w]; exact Hbi) ltac:(discriminate)) as HMp.
    fold M3 in HMp. cbn [b_w bset_w b_o] in HMp.
    assert (HMr : IBMEM v (mkB wl' (true, x :: bs') (b_o b)) (INP - ir_next (w_r wl')) M3).
    { pose proof (ibmem_tr v (mkB (refill wl (x :: bs')) (true, x :: bs') (b_o b)) INP (INP - ir_next (w_r wl')) M3 wl'
                    HMp) as P. cbn [b_w bset_w b_i b_o] in P. apply P.
      - rewrite Ew. symmetry. apply erase_refill.
      - rewrite Hhv', refill_have by lia. rewrite H0. lia.
      - rewrite refill_next. lia.
      - intros j Hj. rewrite refill_have in Hj by lia. rewrite H0 in Hj.
        rewrite tab_rest_nth by lia. rewrite Er.
        rewrite refill_next, Z.add_0_l.
        replace (arr_get (ic_input (w_c (refill wl (x :: bs')))) j)
          with (arr_get (ic_input (w_c (refill wl (x :: bs')))) (ir_next (w_r (refill wl (x :: bs'))) + j))
          by (rewrite refill_next; reflexivity).
        rewrite tab_rest_nth by (rewrite refill_have by lia; lia).
        change (rest_in (refill wl (x :: bs'))) with
               (arr_slice (arr_of_list (rest_in wl ++ x :: bs')) 0 (zlength (rest_in wl ++ x :: bs'))).
        rewrite Rl. cbn [app]. rewrite slice_of_list. reflexivity. }
    clear HMp.
    set (bx := mkB wl' (true, x :: bs') (b_o b)).
    assert (HOe : olre v bx (INP - ir_next (w_r wl')) R2 M3).
    { unfold olre. subst bx. cbn [b_w].
      split; [exact HMr|]. split; [unfold IBFIX; rewrite !FR2 by reflexivity; exact HF|].
      split; [rewrite Ehold, (FR2 (25%bv : reg) eq_refl); exact G26|].
      split; [rewrite Ebits, (FR2 (21%bv : reg) eq_refl); exact G18|].
      split; [rewrite Hhv'; exact R2_10|].
      split; [rewrite Es; exact HT3|]. split; [rewrite Eleft; exact CL3|]. split; [exact TF3|].
      split; [rewrite Eleft; exact Hlf|].
      split; [rewrite Eput; exact CP3|].
      split; [rewrite (FR2 (20%bv : reg) eq_refl); exact G19|].
      split; [rewrite (FR2 (27%bv : reg) eq_refl); exact G22|].
      split; [rewrite (FR2 (18%bv : reg) eq_refl); exact G25|].
      split; [rewrite (FR2 (19%bv : reg) eq_refl); exact G27|].
      rewrite Es, Ebits, Ehold.
      split; [lia|]. split; [lia|]. split; [lia|]. split; [exact Hho|].
      intros j Hj. rewrite tab_rest_nth by lia. rewrite Er. rewrite Hhv' in Hj. apply Hbytes. lia. }
    assert (B3 : ir_bits (w_r (b_w bx)) < 3) by (subst bx; cbn [b_w]; lia).
    assert (H1 : ir_have (w_r (b_w bx)) <> 0) by (subst bx; cbn [b_w]; lia).
    destruct (ol_step_e v C RNG FP bx _ R2 M3 HOe B3 H1) as (R3 & M4 & pc & MS3 & Epc & MF3 & Pr & Px).
    subst bx. cbn [b_w] in Epc, Pr, Px.
    assert (HP4 : HP M4) by exact (HP_mf M M4 HPM (ib_mframe_trans v _ _ _ MF2 MF3)).
    (* the model: the trip that asked, now with a byte *)
    assert (Hlt : (is_have (w_s wl') <? is_ncode (w_s wl')) = true) by (rewrite Es; apply Z.ltb_lt; lia).
    rewrite (ll1_trip k (fun _ => tab_z) wl' (pull1 wl') Hlt (tb_needbits3_pull wl' ltac:(lia) ltac:(lia))).
    assert (Ep : w_s (pull1 wl') = w_s wl) by (rewrite <- Es; reflexivity).
    destruct (lens7_ll1 (pull1 wl') ltac:(rewrite Ep; exact Ll) ltac:(rewrite Ep; lia) ltac:(rewrite Ep; exact L7))
      as (L7' & Ll').
    assert (Hm' : is_mode (w_s (ll1_w (pull1 wl'))) = TABLE)
      by (change (is_mode (w_s (ll1_w (pull1 wl')))) with (is_mode (w_s (pull1 wl'))); rewrite Ep; exact Hmode).
    assert (Hnl' : 257 <= is_nlen (w_s (ll1_w (pull1 wl'))) <= 286)
      by (change (is_nlen (w_s (ll1_w (pull1 wl')))) with (is_nlen (w_s (pull1 wl'))); rewrite Ep; exact Hnl).
    assert (Hnd' : 1 <= is_ndist (w_s (ll1_w (pull1 wl'))) <= 30)
      by (change (is_ndist (w_s (ll1_w (pull1 wl')))) with (is_ndist (w_s (pull1 wl'))); rewrite Ep; exact Hnd).
    assert (Hh' : is_have (w_s (ll1_w (pull1 wl'))) = is_have (w_s wl) + 1).
    { unfold ll1_w. cbn [w_s is_have iset_have]. rewrite Ep. apply wrap32_id. lia. }
    assert (Hnc' : is_ncode (w_s (ll1_w (pull1 wl'))) = is_ncode (w_s wl))
      by (change (is_ncode (w_s (ll1_w (pull1 wl')))) with (is_ncode (w_s (pull1 wl'))); rewrite Ep; reflexivity).
    rewrite Es in Epc, Pr, Px.
    destruct (Z.ltb_spec (is_have (w_s wl) + 1) (is_ncode (w_s wl))) as [Lt|Ge].
    - subst pc.
      pose proof (tab_from_O v C RNG FP HP HP_mf ITC k (bset_w (mkB wl' (true, x :: bs') (b_o b)) (ll1_w (pull1 wl')))
                    (INP - ir_next (w_r wl')) R3 M4 (Pr Lt) HP4
                    ltac:(rewrite b_w_bset, Hh', Hnc'; lia) ltac:(rewrite b_w_bset; exact Hm')
                    ltac:(rewrite b_w_bset; exact L7') ltac:(rewrite b_w_bset; exact Ll')
                    ltac:(rewrite b_w_bset; exact Hnl') ltac:(rewrite b_w_bset; exact Hnd')) as FO.
      rewrite b_w_bset in FO.
      destruct (abind (lenlens_while1 k) (fun _ => tab_z) (ll1_w (pull1 wl'))) as [[|] w1 | w1 | rc w1];
        [| | | exact FO].
      + destruct FO as (R4 & M5 & MS4 & MF4 & CL5). cbn [bset_w] in CL5. exists R4, M5, (INP - ir_next (w_r wl')).
        split; [exact (mstepsF_trans s6a_segs RNG _ _ _ MS2 (mstepsF_trans s6a_segs RNG _ _ _ MS3 MS4))|].
        split; [exact (ib_mframeS_trans_l v SCR _ _ _ (ib_mframe_trans v _ _ _ MF2 MF3) MF4)|].
        exact CL5.
      + destruct FO as (R4 & M5 & MS4 & MF4 & HMb & HPb & HHb & HVb & HCb). cbn [bset_w] in HMb.
        exists R4, M5, (INP - ir_next (w_r wl')).
        split; [exact (mstepsF_trans s6a_segs RNG _ _ _ MS2 (mstepsF_trans s6a_segs RNG _ _ _ MS3 MS4))|].
        split; [exact (ib_mframeS_trans_l v SCR _ _ _ (ib_mframe_trans v _ _ _ MF2 MF3) MF4)|].
        split; [exact HMb|]. split; [exact HPb|]. split; [exact HHb|]. split; [exact HVb | exact HCb].
      + destruct FO as (R4 & M5 & MS4 & MF4 & HLb & HPb). cbn [bset_w] in HLb.
        exists R4, M5, (INP - ir_next (w_r wl')).
        split; [exact (mstepsF_trans s6a_segs RNG _ _ _ MS2 (mstepsF_trans s6a_segs RNG _ _ _ MS3 MS4))|].
        split; [eapply (ib_mframe_trans v); [exact MF2|]; eapply (ib_mframe_trans v); [exact MF3 | exact MF4]|].
        split; [exact HLb | exact HPb].
    - assert (Eq : is_have (w_s wl) + 1 = is_ncode (w_s wl)) by lia.
      subst pc.
      assert (Ex : abind (lenlens_while1 k) (fun _ => tab_z) (ll1_w (pull1 wl')) = tab_z (ll1_w (pull1 wl'))).
      { destruct k as [|k]; [reflexivity|]. apply ll1_exit. apply Z.ltb_ge. rewrite Hh', Hnc'. lia. }
      rewrite Ex.
      pose proof (tab_from_X v C RNG FP HP HP_mf ITC (bset_w (mkB wl' (true, x :: bs') (b_o b)) (ll1_w (pull1 wl')))
                    (INP - ir_next (w_r wl')) R3 M4 (Px Eq) HP4 ltac:(rewrite b_w_bset; exact Hm')
                    ltac:(rewrite b_w_bset; exact L7') ltac:(rewrite b_w_bset; exact Ll')
                    ltac:(rewrite b_w_bset; exact Hnl') ltac:(rewrite b_w_bset; exact Hnd')) as FX.
      rewrite b_w_bset in FX.
      destruct (tab_z (ll1_w (pull1 wl'))) as [[|] w1 | w1 | rc w1]; [| | destruct FX | destruct FX].
      + destruct FX as (R4 & M5 & MS4 & MF4 & CL5). cbn [bset_w] in CL5. exists R4, M5, (INP - ir_next (w_r wl')).
        split; [exact (mstepsF_trans s6a_segs RNG _ _ _ MS2 (mstepsF_trans s6a_segs RNG _ _ _ MS3 MS4))|].
        split; [exact (ib_mframeS_trans_l v SCR _ _ _ (ib_mframe_trans v _ _ _ MF2 MF3) MF4)|].
        exact CL5.
      + destruct FX as (R4 & M5 & MS4 & MF4 & HMb & HPb & HHb & HVb & HCb). cbn [bset_w] in HMb.
        exists R4, M5, (INP - ir_next (w_r wl')).
        split; [exact (mstepsF_trans s6a_segs RNG _ _ _ MS2 (mstepsF_trans s6a_segs RNG _ _ _ MS3 MS4))|].
        split; [exact (ib_mframeS_trans_l v SCR _ _ _ (ib_mframe_trans v _ _ _ MF2 MF3) MF4)|].
        split; [exact HMb|]. split; [exact HPb|]. split; [exact HHb|]. split; [exact HVb | exact HCb].
  Qed.
End ResO.
End FXG.
