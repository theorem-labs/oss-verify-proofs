(*            (shared C5               , rules                ):                               ,                 11-15 text                            (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* DRAFT of the both twin (b3, seat of             ): NOT BUILT, NOT REVIEWED. Made by                   from the ASan template                  (md5         ) with the patch list                               (15 patches). SECOND EDITION (one more conjunct, x28 = 2, for the head after the end). sto_copy_step composed over the both IbA_Sto4a: the both STOREGSM / STOREGS; the frame cells 408 and 472 shown after __asan_memcpy; the new premises 0 < pp and 0 < nx met by the context; the zero-length case ends at sto_Z2 and the statement gains the conjuncts x12 = the new put (for sto_end2) and x28 = 2 (for IBHEAD). sto_copy_step is RE-STATED. *)
(* ZIB_A, arm group Stored (g-residue,           ): the STORED copy loop's copy over the walk's relation on the dsl ASan
   image (the twin of                                ): from the copy +0x800, copy = min(length, have, left),
   __asan_memcpy(W + put, next, copy) (in the footprint form IbMcF6a.asan_memcpy_run6aM of Callee6a r3's
   asan_memcpy_run6a, a section hypothesis), then next / length
   stored, put / have / left advanced, and the loop head +0x77c, or the end +0xa58 when length is 0. IBMEM is of the
   state with frame 288's put (bput), as in IbA_Sto7a / 8a.
   zlib 1.4 (                       ): from the copy proper +0x79c with IbA_Sto8a's STOREGSM (s8 = the copy, put in a2),
   IbA_Sto4a's 1.4 walks (__asan_memcpy's return +0x7bc), back to the head (IbA_Sto3a's sto_C) with IbA_Sto7a's STOREGS,
   or to the end +0x9e4; IBFIXL throughout (s6 holds out_desc in the loop). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbFp6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbMcF6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState InflateArms InfBack.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require DAUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require StackA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowE1.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require ShadowSym. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Callee6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S Require Import InflMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require ZArmsGen.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbLib6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbRt6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbMem6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbIn6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbStk6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbWin6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_Sto2a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_Sto3a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_Sto4a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_Sto6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_Sto7a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_Sto8a.
Import ListNotations.
Local Open Scope Z_scope.
#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Local Ltac keepr :=
  repeat match goal with
  | H : forall q, @?P q -> getr ?R' q = getr ?R q |- context [getr ?R' ?r] => rewrite (H r) by reflexivity
  | H : forall q, getr ?R' q = getr ?R q |- context [getr ?R' ?r] => rewrite (H r)
  end.
Local Ltac pickr k :=
  lazymatch k with
  | 0 => left | 1 => right; left | 2 => right; right; left | 3 => do 3 right; left | 4 => do 4 right; left
  | 5 => do 5 right; left | 6 => do 6 right; left | 7 => do 7 right
  end.
Local Ltac mfr k :=
  apply ib_mframe_w; rewrite ?length_Z_to_le_bytes; [lia | lia | intros ? ?; pickr k; lia].
Local Ltac zl := cbn [Z.of_nat Pos.of_succ_nat Pos.succ] in *; lia.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

Section Copy.
  Variable v : ibcv.
  Hypothesis C : ibctx v.
  Variable RNG : footprint.
  Hypothesis FP : IBFP v RNG.
  Hypothesis AMEMCPY : asan_memcpy_run6aM.
  Local Abbreviation sp := (bc_sp v).
  Local Abbreviation FA := (fa_of (bc_sp v)).
  Local Abbreviation S := (bc_S v).
  Local Abbreviation CP := (bc_CP v).
  Local Abbreviation W := (bc_W v).
  Local Abbreviation WN := (bc_WN v).
  Local Abbreviation NF := (bc_NF v).
  Local Abbreviation CSP := (bc_CSP v).

  Lemma sto_copy_step : forall (b : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.ibst) (p0 I0 : Z) (R : bvmap 5 word) (M : word -> option byte),
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.IBMEM v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.bput b p0) I0 M -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.IBFIXL v R ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_Sto8a.STOREGSM v b (Z.min (Z.min (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_length (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_s (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b))) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_have (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b)))) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_left (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b)))) R ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (S + 108) 4 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_length (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_s (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b))) ->
    0 < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_length (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_s (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b)) <= 65535 -> 0 < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_have (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b)) < 2 ^ 31 -> 0 < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_left (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b)) ->
    0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_put (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b)) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_put (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b)) + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_left (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b)) <= WN ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_put (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b)) + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_left (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b)) <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_len (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_window (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_s (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b))) ->
    (forall j, 0 <= j < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_have (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b)) ->
               0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ic_input (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_c (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b))) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_next (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b)) + j) < 256) ->
    exists R' M' pc', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_Sto3a.sto_M) M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw pc') M' OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.ib_mframe v M M'
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.IBMEM v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.bput (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.bset_w b (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.stored_copy (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b))) p0) I0 M' /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.IBFIXL v R'
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_Sto7a.STOREGS v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.bset_w b (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.stored_copy (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b))) R'
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 12 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (W + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_put (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.stored_copy (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b))))
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 28 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw 2
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M' (S + 108) 4 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_length (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_s (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.stored_copy (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b))))
      /\ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_length (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_s (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.stored_copy (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b))) <> 0 /\ pc' = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_Sto2a.sto_C
          \/ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_length (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_s (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.stored_copy (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b))) = 0 /\ pc' = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_Sto4a.sto_Z2).
  Proof using AMEMCPY C FP.
    intros b p0 I0 R M HM HF HR Clen HL Hh Hl Hp HpW Hpa Hin.
    pose proof (bx_sp v C) as (Csp1 & Csp2 & Csp3 & Csp4). pose proof (bx_S v C) as (CS1 & CS2 & CS3).
    pose proof (bx_CP v C) as (CC1 & CC2 & CC3). pose proof (bx_NF v C) as (CNF1 & CNF2 & CNF3).
    pose proof (bx_CSP v C) as (CC'1 & CC'2 & CC'3). pose proof (bx_W v C) as (CW1 & CW2 & CW3).
    pose proof (bx_INP v C) as (CI1 & CI2 & CI3). pose proof (bx_NIN v C) as (CN1 & CN2 & CN3 & CN4).
    pose proof (bx_am v C) as (Am_C & Am_F & Am_N & Am_Z & Am_S & Am_P & Am_W & Am_I & Am_n & _).
    pose proof (fa_of_bounds (bc_sp v)) as (Fa1 & Fa2). unfold IB_SAVE, IB_NFR, IB_CSTK in *.
    pose proof (bx_CShi v C) as CShi. unfold IB_CSTK in CShi.
    assert (S47 : S + 7176 <= 2 ^ 47) by (clear - Am_S; unfold amem_rng, SHB, HIGHMEM_LO in Am_S; lia).
    assert (W47 : W + WN <= 2 ^ 47) by (clear - Am_W CW1; unfold amem_rng, SHB, HIGHMEM_LO in Am_W; lia).
    assert (CSPm : CSP mod 8 = 0) by (clear - CC'3; Z.div_mod_to_equations; lia).
    (* the layout's disjunctions, hidden from lia until used *)
    assert (DSW : hd (S + 7176 <= W \/ W + WN <= S)) by exact (bx_d_SW v C).
    assert (DSF : hd (S + 7176 <= FA \/ FA + 504 <= S)).
    { unfold hd. assert (P : forall x, S <= x < S + 7176 -> ~ (FA <= x < FA + (sp - FA))).
      { intros x Hx. pose proof (proj1 (proj2 (bx_d_sS v C x Hx))) as H. lia. }
      pose proof (ptw_iv S 7176 FA (sp - FA) ltac:(lia) ltac:(lia) P). lia. }
    assert (DSN : hd (S + 7176 <= NF \/ NF + 64 <= S)).
    { unfold hd. assert (P : forall x, S <= x < S + 7176 -> ~ (NF <= x < NF + 64)).
      { intros x Hx. pose proof (proj2 (proj2 (bx_d_sS v C x Hx))) as H. unfold IB_NFR in H. lia. }
      pose proof (ptw_iv S 7176 NF 64 ltac:(lia) ltac:(lia) P). lia. }
    assert (DSs : hd (S + 7176 <= CSP - 16384 \/ CSP <= S)).
    { unfold hd. assert (P : forall x, S <= x < S + 7176 -> ~ (CSP - 16384 <= x < CSP - 16384 + 16384)).
      { intros x Hx. pose proof (proj1 (bx_d_sS v C x Hx)) as H. unfold IB_CSTK in H. lia. }
      pose proof (ptw_iv S 7176 (CSP - 16384) 16384 ltac:(lia) ltac:(lia) P). lia. }
    assert (DWs : hd (W + WN <= CSP - 16384 \/ CSP <= W)).
    { unfold hd. assert (P : forall x, W <= x < W + WN -> ~ (CSP - 16384 <= x < CSP - 16384 + 16384)).
      { intros x Hx. pose proof (proj1 (bx_d_sW v C x Hx)) as H. unfold IB_CSTK in H. lia. }
      pose proof (ptw_iv W WN (CSP - 16384) 16384 ltac:(lia) ltac:(lia) P). lia. }
    assert (DNF : hd (NF + 64 <= FA \/ sp <= NF)) by exact (bx_d_fN v C).
    pose proof HF as (F2 & F8 & F9 & F23 & F3 & F4).
    pose proof HR as (G19 & G24 & G21 & G20 & G18 & G17).
    (* the model's numbers *)
    set (len := is_length (w_s (b_w b))) in *. set (have := ir_have (w_r (b_w b))) in *.
    set (left := ir_left (w_r (b_w b))) in *. set (put := ir_put (w_r (b_w b))) in *.
    set (next := ir_next (w_r (b_w b))) in *.
    set (cp := Z.min (Z.min len have) left) in *.
    assert (Hcp : 0 < cp /\ cp <= len /\ cp <= have /\ cp <= left) by (subst cp; lia).
    (* the source buffer: strm->next_in's or in()'s *)
    pose proof (bm_inrng _ _ _ _ HM) as (_ & Hr). cbn [bput setput bset_w b_w w_r wset_r irset_put ir_have ir_next] in Hr.
    fold have next in Hr.
    pose proof (bm_sh _ _ _ _ HM) as (_ & _ & ZS & _ & _ & Zw & Zi & Zn & _ & _ & _ & _ & Stk).
    pose proof (bm_awin _ _ _ _ HM) as (Aw & Ai & An).
    assert (SRC : exists B0 BN, (rng RNG B0 BN /\ win_sh RNG B0 BN) /\ B0 <= I0 + next /\ I0 + next + have <= B0 + BN /\ 0 < B0 /\ B0 + BN <= 2 ^ 47
                  /\ shz s6a_segs M B0 BN /\ Callee6a.asan_win M B0 BN /\ hd (B0 + BN <= W \/ W + WN <= B0)
                  /\ hd (B0 + BN <= CSP - 16384 \/ CSP <= B0) /\ hd (B0 + BN <= NF \/ NF + 64 <= B0)
                  /\ hd (B0 + BN <= S \/ S + 7176 <= B0)).
    { destruct Hr as [Hr|[Hr|Hr]]; [lia | |].
      - assert (HNN : 0 < bc_NN v) by lia.
        exists (bc_NIN v), (bc_NN v). split; [exact (conj (fp_nin v RNG FP HNN) (fp_wshn v RNG FP HNN))|]. split; [lia|]. split; [lia|]. split; [lia|].
        split; [clear - Am_n CN1 HNN; unfold amem_rng, SHB, HIGHMEM_LO in Am_n; lia|].
        split; [exact (Zn HNN)|]. split; [exact (An HNN)|].
        split; [exact (bx_d_NW v C)|].
        split.
        { unfold hd. assert (P : forall x, bc_NIN v <= x < bc_NIN v + bc_NN v -> ~ (CSP - 16384 <= x < CSP - 16384 + 16384)).
          { intros x Hx. pose proof (proj1 (bx_d_sN v C x Hx)) as H. unfold IB_CSTK in H. lia. }
          pose proof (ptw_iv (bc_NIN v) (bc_NN v) (CSP - 16384) 16384 HNN ltac:(lia) P). lia. }
        split.
        { unfold hd. assert (P : forall x, bc_NIN v <= x < bc_NIN v + bc_NN v -> ~ (NF <= x < NF + 64)).
          { intros x Hx. pose proof (proj2 (proj2 (bx_d_sN v C x Hx))) as H. unfold IB_NFR in H. lia. }
          pose proof (ptw_iv (bc_NIN v) (bc_NN v) NF 64 HNN ltac:(lia) P). lia. }
        exact (bx_d_NS v C).
      - assert (HNN : 0 < bc_INN v) by lia.
        exists (bc_INP v), (bc_INN v). split; [exact (conj (fp_inp v RNG FP HNN) (fp_wshi v RNG FP HNN))|]. split; [lia|]. split; [lia|]. split; [lia|].
        split; [clear - Am_I CI1 HNN; unfold amem_rng, SHB, HIGHMEM_LO in Am_I; lia|].
        split; [exact (Zi HNN)|]. split; [exact (Ai HNN)|].
        split; [exact (bx_d_IW v C)|].
        split.
        { unfold hd. assert (P : forall x, bc_INP v <= x < bc_INP v + bc_INN v -> ~ (CSP - 16384 <= x < CSP - 16384 + 16384)).
          { intros x Hx. pose proof (proj1 (bx_d_sI v C x Hx)) as H. unfold IB_CSTK in H. lia. }
          pose proof (ptw_iv (bc_INP v) (bc_INN v) (CSP - 16384) 16384 HNN ltac:(lia) P). lia. }
        split.
        { unfold hd. assert (P : forall x, bc_INP v <= x < bc_INP v + bc_INN v -> ~ (NF <= x < NF + 64)).
          { intros x Hx. pose proof (proj2 (proj2 (bx_d_sI v C x Hx))) as H. unfold IB_NFR in H. lia. }
          pose proof (ptw_iv (bc_INP v) (bc_INN v) NF 64 HNN ltac:(lia) P). lia. }
        exact (bx_d_IS v C). }
    destruct SRC as (B0 & BN & (RB & WB) & SB1 & SB2 & SB3 & SB4 & SBz & SBw & DBW & DBs & DBN & DBS).
    clear Hr Zi Zn Ai An.
    pose proof (bm_next _ _ _ _ HM) as Cnx. cbn [bput setput bset_w b_w w_r wset_r irset_put ir_next] in Cnx.
    fold next in Cnx.
    pose proof (bm_in _ _ _ _ HM) as Cin.
    cbn [bput setput bset_w b_w w_r w_c wset_r irset_put ir_have ir_next] in Cin. fold have next in Cin.
    (* the copy's registers, up to __asan_memcpy *)
    destruct (sto_m_copy RNG M R NF cp (W + put) (I0 + next) G17 G20 G19
                ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) Cnx (fp_nfslot v RNG FP))
      as (R1 & MS1 & R1_10 & R1_11 & R1_12 & R1_1 & R1_26 & FR1).
    (* the source bytes, and __asan_memcpy *)
    assert (Hn : Z.of_nat (Z.to_nat cp) = cp) by lia.
    pose proof (cells_rdn_bytes s6a_segs M (I0 + next) have (fun j => arr_get (ic_input (w_c (b_w b))) (next + j))
                  0 (Z.to_nat cp) Cin ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as Hsrc.
    rewrite Z.add_0_r in Hsrc.
    set (bs := cbytes (fun j => arr_get (ic_input (w_c (b_w b))) (next + j)) 0 (Z.to_nat cp)) in *.
    assert (Lbs : Z.of_nat (length bs) = cp) by (subst bs; rewrite cbytes_length; exact Hn).
    assert (RET : ret_ok (zw sto_MR)) by (unfold sto_MR, ret_ok, v_jalr, jalr_tgtZ; apply bv_eq; vm_compute; reflexivity).
    pose proof (proj2 (proj1 (stk16_split M CSP CSPm ltac:(lia)) Stk)) as Stk4.
    assert (AmC4 : amem_rng (CSP - 4096) 4096) by (unfold amem_rng in *; lia).
    destruct (AMEMCPY RNG M R1 (W + put) (I0 + next) (Z.to_nat cp) bs (zw sto_MR) CSP Hsrc)
      as (R2 & M2 & MS2 & R2_10 & R2_2 & FR2 & HA2 & Hstk2 & HG2 & Hinv2).
    - lia.
    - rewrite Hn. lia.
    - lia.
    - rewrite Hn. lia.
    - rewrite Hn. unfold hd in DBW. lia.
    - rewrite Hn. intros x Hx. apply (bm_map_W _ _ _ _ HM). lia.
    - rewrite Hn. intros _.
      split; [exact (shz_sub M B0 BN (I0 + next) cp ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) SBz)|].
      split; [exact (shz_sub M W WN (W + put) cp ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) Zw)|].
      split; [exact (asan_win_sub M B0 BN (I0 + next) cp ltac:(lia) ltac:(lia) ltac:(lia) SBw)|].
      exact (asan_win_sub M W WN (W + put) cp ltac:(lia) ltac:(lia) ltac:(lia) Aw).
    - exact (bm_rt _ _ _ _ HM).
    - exact (bm_inv _ _ _ _ HM).
    - unfold Callee6a.AM_STK. lia.
    - lia.
    - exact Stk4.
    - intros x Hx. apply (bm_map_cs _ _ _ _ HM). unfold Callee6a.AM_STK, IB_CSTK in *. lia.
    - rewrite Hn. unfold Callee6a.AM_STK. unfold hd in DWs. lia.
    - rewrite Hn. unfold Callee6a.AM_STK. unfold hd in DBs. lia.
    - exact RET.
    - exact R1_1.
    - change (reg_get R1 2) with (getr R1 2). keepr. exact F2.
    - exact R1_10.
    - exact R1_11.
    - change (reg_get R1 12) with (getr R1 12). rewrite R1_12, Hn. reflexivity.
    - exact (fp_img v RNG FP).
    - eapply rng_sub; [exact (fp_cstk v RNG FP) | unfold Callee6a.AM_STK, IB_CSTK; lia | unfold Callee6a.AM_STK, IB_CSTK; lia].
    - rewrite Hn. eapply rng_sub; [exact RB | lia | lia].
    - rewrite Hn. eapply rng_sub; [exact (fp_W v RNG FP) | lia | lia].
    - rewrite Hn. intros _.
      split; [exact (win_sh_sub RNG B0 BN (I0 + next) cp WB ltac:(lia) ltac:(lia) ltac:(lia))|].
      exact (win_sh_sub RNG W WN (W + put) cp (fp_wsh v RNG FP) ltac:(lia) ltac:(lia) ltac:(lia)).
    - (* the window: the blit *)
      assert (Hsrc' : forall k, 0 <= k < Z.of_nat (length bs) ->
                bv_unsigned (nth (Z.to_nat k) bs (Z_to_bv 8 0)) = arr_get (ic_input (w_c (b_w b))) (next + k)).
      { intros k Hk. rewrite Lbs in Hk. subst bs.
        rewrite (cbytes_nth _ (Z.to_nat cp) (Z.to_nat k) 0) by lia.
        rewrite Z2Nat.id by lia. rewrite Z_to_bv_small; [f_equal; lia|].
        unfold bv_modulus. cbn. pose proof (Hin (0 + k) ltac:(lia)). lia. }
      pose proof (ibmem_wcpy v C (bput b p0) I0 M M2 put bs (ic_input (w_c (b_w b))) next HM ltac:(lia)
                    ltac:(rewrite Lbs; lia)
                    ltac:(rewrite Lbs; cbn [bput setput bset_w b_w w_s wset_r]; lia)
                    Hsrc' HA2 Hstk2 HG2 Hinv2) as HMa.
      rewrite Lbs in HMa.
      (* the facts the walk after __asan_memcpy reads *)
      pose proof (bm_sh _ _ _ _ HMa) as (_ & _ & ZS2 & _).
      pose proof (bm_next _ _ _ _ HMa) as Cnx2.
      cbn [bput setput bset_w b_w w_r wset_s wset_r irset_put ir_next] in Cnx2. fold next in Cnx2.
      pose proof (bm_fr _ _ _ _ HMa) as Hfr2.
      assert (C408 : cell s6a_segs M2 (FA + 408) 8 (S + 108)).
      { apply (ib_fslot v M2); [exact Hfr2 | unfold ib_fslots; cbn [In]; repeat (first [left; reflexivity | right])]. }
      assert (C472 : cell s6a_segs M2 (FA + 472) 8 (NF + 32)).
      { apply (ib_fslot v M2); [exact Hfr2 | unfold ib_fslots; cbn [In]; repeat (first [left; reflexivity | right])]. }
      assert (Clen2 : cell s6a_segs M2 (S + 108) 4 len).
      { eapply cell_agree_out; [exact HA2 | | lia | zl |].
        - intros x Hx Hin'. unfold StackA.stk_out, Callee6a.AM_STK in Hin'. cbn [in_franges] in Hin'.
          destruct Hin' as [Hin'|[Hin'|[]]]; [unfold hd in DSs; zl |].
          exact (no_shadow_in S 7176 (CSP - 4096) 4096 x Am_S AmC4 ltac:(lia) ltac:(zl) Hin').
        - apply cell_write_other; [exact Clen | lia | zl | lia | rewrite Lbs; lia | rewrite Lbs; unfold hd in DSW; zl]. }
      assert (WNm : forall x : word, NF + 32 <= bv_unsigned x < NF + 40 -> M2 x <> None).
      { intros x Hx. apply (bm_map_N _ _ _ _ HMa). unfold IB_NFR. lia. }
      assert (W92 : forall x : word, S + 108 <= bv_unsigned x < S + 112 -> M2 x <> None).
      { intros x Hx. apply (bm_map_S _ _ _ _ HMa). lia. }
      assert (DNF' : NF + 40 <= FA \/ FA + 504 <= NF + 32) by (unfold hd in DNF; lia).
      assert (DNS : NF + 40 <= S \/ S + 7176 <= NF + 32) by (unfold hd in DSN; lia).
      assert (DS : S + 7176 <= FA \/ FA + 504 <= S) by exact DSF.
      set (M3 := wbytes (wbytes M2 (zw (NF + 32)) (Z_to_le_bytes 8 (I0 + next + cp))) (zw (S + 108))
                        (Z_to_le_bytes 4 (len - cp))).
      (* after __asan_memcpy: next / length stored, put / have / left advanced, the head or the end *)
      assert (BK : exists R3 pc3, mstepsF s6a_segs RNG (mkst R2 (zw sto_MR) M2 s6a_rom) (mkst R3 (zw pc3) M3 s6a_rom)
                   /\ getr R3 19 = zw (W + put + cp) /\ getr R3 24 = zw (have - cp) /\ getr R3 21 = zw (left - cp)
                   /\ getr R3 20 = zw (len - cp) /\ getr R3 12 = zw (W + put + cp) /\ getr R3 17 = zw (NF + 32)
                   /\ getr R3 28 = zw 2
                   /\ (forall q, reg_in q [10; 11; 12; 17; 19; 20; 21; 24; 26; 28]%bv = false -> getr R3 q = getr R2 q)
                   /\ (len - cp <> 0 /\ pc3 = sto_C \/ len - cp = 0 /\ pc3 = sto_Z2)).
      { destruct (Z.eq_dec (len - cp) 0) as [Z0|Z0].
        - destruct (sto_m_back0 M2 R2 FA S NF len cp have left (W + put) (I0 + next) RNG
                      ltac:(keepr; exact F9) ltac:(keepr; exact G18) ltac:(keepr; exact R1_26)
                      ltac:(keepr; exact G20) ltac:(keepr; exact G19) ltac:(keepr; exact G24)
                      ltac:(keepr; exact G21)
                      ltac:(lia) ltac:(lia) CS3 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)
                      ltac:(lia) DS DNF' DNS Am_S Am_N ZS2 C472 Cnx2 C408 Clen2 WNm W92
                      (fp_frame472 v RNG FP C) (fp_S v RNG FP) (fp_shS v RNG FP C) (fp_nfslot v RNG FP) Z0)
            as (R3 & MS3 & A19 & A24 & A21 & A20 & A12 & A17 & A28 & FR3).
          exists R3, sto_Z2. split; [exact MS3|].
          split; [rewrite A19; f_equal; lia|]. split; [exact A24|]. split; [exact A21|]. split; [exact A20|].
          split; [rewrite A12; f_equal; lia|]. split; [exact A17|]. split; [exact A28|].
          split; [exact FR3|]. right. split; [exact Z0 | reflexivity].
        - destruct (sto_m_back M2 R2 FA S NF len cp have left (W + put) (I0 + next) RNG
                      ltac:(keepr; exact F9) ltac:(keepr; exact G18) ltac:(keepr; exact R1_26)
                      ltac:(keepr; exact G20) ltac:(keepr; exact G19) ltac:(keepr; exact G24)
                      ltac:(keepr; exact G21)
                      ltac:(lia) ltac:(lia) CS3 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)
                      ltac:(lia) DS DNF' DNS Am_S Am_N ZS2 C472 Cnx2 C408 Clen2 WNm W92
                      (fp_frame472 v RNG FP C) (fp_S v RNG FP) (fp_shS v RNG FP C) (fp_nfslot v RNG FP) Z0)
            as (R3 & MS3 & A19 & A24 & A21 & A20 & A12 & A17 & A28 & FR3).
          exists R3, sto_C. split; [exact MS3|].
          split; [rewrite A19; f_equal; lia|]. split; [exact A24|]. split; [exact A21|]. split; [exact A20|].
          split; [rewrite A12; f_equal; lia|]. split; [exact A17|]. split; [exact A28|].
          split; [exact FR3|]. left. split; [exact Z0 | reflexivity]. }
      destruct BK as (R3 & pc3 & MS3 & R3_19 & R3_24 & R3_21 & R3_20 & R3_12 & R3_17 & R3_28 & FR3 & Hpc).
      (* the relation: next / have, then length *)
      assert (Ew : wrap32 (have - cp) = have - cp) by (apply wrap32_id; lia).
      assert (El : wrap32 (left - cp) = left - cp) by (apply wrap32_id; lia).
      assert (EL : wrap32 (len - cp) = len - cp) by (apply wrap32_id; lia).
      pose proof (ibmem_adv v C _ I0 M2 cp (wrap32 (have - cp)) HMa
                    ltac:(cbn [bset_w bput setput b_w w_r wset_s wset_r irset_put ir_have]; lia)
                    ltac:(cbn [bset_w bput setput b_w w_r wset_s wset_r irset_put ir_have]; rewrite Ew; reflexivity))
        as HMb.
      pose proof (ibmem_lenst v C _ (setput (stored_copy (b_w b)) p0) I0 _ (wrap32 (len - cp)) HMb
                    eq_refl eq_refl eq_refl eq_refl eq_refl) as HMc.
      rewrite EL in HMc.
      assert (Esc_put : ir_put (w_r (stored_copy (b_w b))) = put + cp) by reflexivity.
      assert (Esc_have : ir_have (w_r (stored_copy (b_w b))) = wrap32 (have - cp)) by reflexivity.
      assert (Esc_left : ir_left (w_r (stored_copy (b_w b))) = wrap32 (left - cp)) by reflexivity.
      assert (Esc_len : is_length (w_s (stored_copy (b_w b))) = wrap32 (len - cp)) by reflexivity.
      (* ib_mframe: __asan_memcpy's writes (the window, the callee's stack and its shadow), then next's slot, state *)
      assert (MF2 : ib_mframe v M M2).
      { split; [exact HG2|]. intros x X1 X2 X3 X4 X5 X6 X7 X8.
        rewrite (HA2 x).
        - apply wbytes_inside; [lia | rewrite Lbs; lia | rewrite Lbs; intros Hx; apply X8; lia].
        - intros Hin'. pose proof (stk_out_sub CSP (bv_unsigned x) CSPm ltac:(lia) Hin') as Hin2.
          unfold StackA.stk_out in Hin2. cbn [in_franges] in Hin2. unfold IB_CSTK in X3, X4.
          destruct Hin2 as [Hin2|[Hin2|[]]]; [apply X3; lia | apply X4; exact Hin2]. }
      exists R3, M3, pc3.
      split; [exact (mstepsF_trans s6a_segs RNG _ _ _ MS1 (mstepsF_trans s6a_segs RNG _ _ _ MS2 MS3))|].
      split.
      { apply (ib_mframe_trans v M M2 M3 MF2). subst M3.
        apply (ib_mframe_trans v _ (wbytes M2 (zw (NF + 32)) (Z_to_le_bytes 8 (I0 + next + cp))) _); [mfr 1 | mfr 3]. }
      split; [exact HMc|].
      split.
      { unfold IBFIXL. split; [keepr; exact F2|]. split; [keepr; exact F8|]. split; [keepr; exact F9|].
        split; [keepr; exact F23|]. split; [keepr; exact F3 | keepr; exact F4]. }
      split.
      { unfold STOREGS. change (b_w (bset_w b (stored_copy (b_w b)))) with (stored_copy (b_w b)).
        rewrite Esc_put, Esc_have, Esc_left, Esc_len, Ew, El, EL.
        split; [rewrite R3_19; f_equal; lia|]. split; [exact R3_24|]. split; [exact R3_21|].
        split; [exact R3_20|]. split; [keepr; exact G18 | exact R3_17]. }
      split; [rewrite Esc_put, R3_12; f_equal; lia|].
      split; [exact R3_28|].
      rewrite Esc_len, EL.
      split; [subst M3; apply cell_write_same; lia | exact Hpc].
  Qed.
End Copy.
End FXG.
