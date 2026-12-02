(*            (shared C5               , rules                ):                               ,                 11-15 text                            (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* DRAFT of the both twin (b3, seat of             ): NOT BUILT, NOT REVIEWED. Made by                   from the ASan template                  (md5         ) with the patch list                            (16 patches). sto_room_step composed over the both IbA_Sto3a and IbCb6a.ib_out_run: STOREGSM on x19 / x24 / x21 / x20 / x18 / x17; out() and its descriptor from frame cells; the frame cell 472 shown after the room for the reload of the address of next; left's cell FA + 376, ret x10, END-twin x18. STOREGSM and sto_room_step are RE-STATED. *)
(* ZIB_A, arm group Stored (g-residue,           ): the STORED copy loop's ROOM over the walk's relation on the dsl
   ASan image (the twin of                                , up to the copy): from the left check +0x79c, room left (on
   to the copy), or a full window: whave = wsize, put = window, out(out_desc, window, wsize) (IbCb6a.ib_out_run), then
   on to the copy, or out() says stop (left back to frame 400, inf_leave with Z_BUF_ERROR). IBMEM is of the state with
   frame 288's put (bput), as in IbA_Sto7a. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbFp6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState InflateArms InfBack.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require DAUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowE1.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require ShadowSym.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S Require Import InflMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require ZArmsGen.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbLib6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbRt6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbMem6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbCb6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbIn6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbPull6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbOut6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_Sto1a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_Sto2a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_Sto3a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_Sto5a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_Sto6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_Sto7a.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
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

(* a Prop lia does not look into: the layout's disjunctions stay out of every lia call until unfolded *)
Definition hd (P : Prop) : Prop := P.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

Section Room.
  Variable v : ibcv.
  Hypothesis C : ibctx v.
  Variable RNG : footprint.
  Hypothesis FP : IBFP v RNG.
  Local Abbreviation FA := (fa_of (bc_sp v)).
  Local Abbreviation S := (bc_S v).
  Local Abbreviation CP := (bc_CP v).
  Local Abbreviation W := (bc_W v).
  Local Abbreviation CSP := (bc_CSP v).

  (** at the copy proper (+ 0x79c, zlib 1.4,                        ): IbA_Sto7a's STOREGS with s8 = the copy (IbA_Sto3a
      computes min(length, have, left) into s8 before + 0x79c); length itself is in its cell S + 108 *)
  (* BOTH (b3): IbA_Sto7a's STOREGS with s4 = the copy *)
  Definition STOREGSM (b : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.ibst) (cp : Z) (R : bvmap 5 word) : Prop :=
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 19 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (W + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_put (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b))) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 24 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_have (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b)))
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 21 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_left (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b))) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 20 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw cp
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 18 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ((S + 108) / 2 ^ 3 + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 17 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.bc_NF v + 32).

  Lemma sto_room_step : forall (b : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.ibst) (p0 I0 : Z) (R : bvmap 5 word) (M : word -> option byte),
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.IBMEM v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.bput b p0) I0 M -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.IBFIXL v R -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_Sto7a.STOREGS v b R ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (S + 108) 4 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_length (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_s (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b))) ->
    0 < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_length (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_s (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b)) <= 65535 -> 0 < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_have (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b)) < 2 ^ 31 -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_left (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b)) ->
    0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_put (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b)) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_put (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b)) + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_left (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b)) = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_wsize (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_s (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b)) ->
    0 < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_wsize (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_s (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b)) <= 32768 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_wsize (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_s (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b)) <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.bc_WN v ->
    (forall j, 0 <= j < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_wsize (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_s (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b)) -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_window (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_s (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b))) j < 256) ->
    0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ZArmsGen.ibo_total (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_o b) <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.IB_OUT_MAX -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ZArmsGen.ibo_calls (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_o b) < 2 ^ 62 ->
    0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ZArmsGen.ibo_h (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_o b) < 2 ^ 64 ->
    exists R2 M2 pc2, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_Sto3a.sto_O) M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw pc2) M2 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.ib_mframe v M M2 /\
      match OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.ROOM OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ZArmsGen.ib_out b with
      | OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.BOk _ _ b2 => pc2 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_Sto3a.sto_M /\ (exists I2, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.IBMEM v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.bput b2 p0) I2 M2) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.IBFIXL v R2
          /\ STOREGSM b2 (Z.min (Z.min (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_length (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_s (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b2))) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_have (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b2)))) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_left (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b2)))) R2
          /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M2 (S + 108) 4 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_length (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_s (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b2))) /\ 0 < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_left (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b2))
      (* zlib 1.4, "IBFIX set": both leaves give s6 = strm (Sto7a's in() stub, Sto3a.sto_or_stop's `ld s6`) *)
      | OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.BOut _ b2 => pc2 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.pcb_leave /\ (exists I2 p2, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.IBMEM v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.bput b2 p2) I2 M2) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.IBFIX v R2 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.IBVARSL v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b2) R2
          /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M2 (FA + 376) 8 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_left (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b2)))
          /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R2 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_ret (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b2)))
          /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R2 18 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (if OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_ret (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b2)) =? OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.Z_STREAM_END then OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.Z_BUF_ERROR else OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_ret (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b2)))
      end.
  Proof.
    intros b p0 I0 R M HM HF HR Clen HL Hh Hl Hp Hpl Hws HwN Hwb Hto Hca Hhh.
    pose proof (bx_sp v C) as (Csp1 & Csp2 & Csp3 & Csp4). pose proof (bx_S v C) as (CS1 & CS2 & CS3).
    pose proof (bx_CP v C) as (CC1 & CC2 & CC3). pose proof (bx_NF v C) as (CNF1 & CNF2 & CNF3).
    pose proof (bx_CSP v C) as (CC'1 & CC'2 & CC'3). pose proof (bx_W v C) as (CW1 & CW2 & CW3).
    pose proof (bx_am v C) as (Am_C & Am_F & Am_N & Am_Z & Am_S & Am_P & Am_W & _).
    pose proof (fa_of_bounds (bc_sp v)) as (Fa1 & Fa2). unfold IB_SAVE, IB_NFR in *.
    pose proof (bx_W8 v C) as W8. pose proof (bx_o_S v C) as OS.
    assert (CST : IB_CSTK = 16384) by reflexivity.
    assert (S47 : S + 7176 <= 2 ^ 47) by (clear - Am_S; unfold amem_rng, SHB, HIGHMEM_LO in Am_S; lia).
    assert (P47 : CP + 48 <= 2 ^ 47) by (clear - Am_P CC1; unfold amem_rng, SHB, HIGHMEM_LO in Am_P; lia).
    assert (W47 : W + bc_WN v <= 2 ^ 47) by (clear - Am_W CW1; unfold amem_rng, SHB, HIGHMEM_LO in Am_W; lia).
    (* the layout's disjunctions, hidden from lia (each doubles every lia call's work); unfolded where used *)
    assert (DSC : hd (S + 7176 <= CP \/ CP + 48 <= S)) by exact (bx_d_SC v C).
    assert (DCW : hd (CP + 48 <= W \/ W + bc_WN v <= CP)) by exact (bx_d_CW v C).
    assert (DSW : hd (S + 7176 <= W \/ W + bc_WN v <= S)) by exact (bx_d_SW v C).
    assert (DSF : hd (S + 7176 <= FA \/ FA + 504 <= S)).
    { unfold hd. assert (P : forall x, S <= x < S + 7176 -> ~ (FA <= x < FA + (bc_sp v - FA))).
      { intros x Hx. pose proof (proj1 (proj2 (bx_d_sS v C x Hx))) as H. lia. }
      pose proof (ptw_iv S 7176 FA (bc_sp v - FA) ltac:(lia) ltac:(lia) P). lia. }
    assert (DCs : hd (CSP <= CP \/ CP + 48 <= CSP - 8)).
    { unfold hd. assert (P : forall x, CP <= x < CP + 48 -> ~ (CSP - 16384 <= x < CSP - 16384 + 16384)).
      { intros x Hx. pose proof (proj1 (bx_d_sC v C x Hx)) as H. lia. }
      pose proof (ptw_iv CP 48 (CSP - 16384) 16384 ltac:(lia) ltac:(lia) P). lia. }
    assert (DWs : hd (CSP <= W \/ W + bc_WN v <= CSP - 8)).
    { unfold hd. assert (P : forall x, W <= x < W + bc_WN v -> ~ (CSP - 16384 <= x < CSP - 16384 + 16384)).
      { intros x Hx. pose proof (proj1 (bx_d_sW v C x Hx)) as H. lia. }
      pose proof (ptw_iv W (bc_WN v) (CSP - 16384) 16384 ltac:(lia) ltac:(lia) P). lia. }
    pose proof HF as (F2 & F8 & F9 & F23 & F3 & F4).
    pose proof HR as (G19 & G24 & G21 & G20 & G18 & G17).
    pose proof (bm_fr _ _ _ _ HM) as Hfr.
    destruct (Z.eq_dec (ir_left (w_r (b_w b))) 0) as [L0|L1].
    2:{ (* room left: copy = min(length, have, left) into s8 (IbA_Sto3a, zlib 1.4) *)
        destruct (sto_o_go RNG M R (is_length (w_s (b_w b))) (ir_have (w_r (b_w b))) (ir_left (w_r (b_w b)))
                    G21 G24 G20 ltac:(lia) ltac:(lia) ltac:(lia)) as (R1 & MS & R1_20 & R1_10 & FR1).
        rewrite (room_left b L1).
        exists R1, M, sto_M. split; [exact MS|]. split; [apply ib_mframe_refl|].
        split; [reflexivity|]. split; [exists I0; exact HM|].
        split; [unfold IBFIXL; rewrite !FR1 by reflexivity; exact HF|].
        split.
        { unfold STOREGSM. split; [keepr; exact G19|]. split; [keepr; exact G24|]. split; [keepr; exact G21|].
          split; [exact R1_20|]. split; [keepr; exact G18 | keepr; exact G17]. }
        split; [exact Clen | lia]. }
    (* the window is full: whave = wsize, out(window, wsize) *)
    rewrite L0 in G21.
    set (ws := is_wsize (w_s (b_w b))) in *.
    pose proof (bm_sh _ _ _ _ HM) as (G1s & G2s & ZS & ZZ & Zc & Zw & _ & _ & _ & _ & _ & _ & Stk).
    pose proof (ibmem_sf v _ I0 M HM) as SF0. cbn [bput setput bset_w b_w w_s wset_r] in SF0.
    destruct SF0 as (Smode & Slast & Sws & Swh & Swp & Swin & Stabs & Sarrs).
    pose proof (shadow_of_range (S + 88) ltac:(lia)) as R72. pose proof (shadow_of_range (S + 72) ltac:(lia)) as R60.
    pose proof (shadow_of_range (S + 76) ltac:(lia)) as R64. unfold SHB in R72, R60, R64.
    destruct (sto_o_out RNG M R FA S CP W ws F9 G21 ltac:(lia) ltac:(lia) CS3 ltac:(lia) ltac:(lia) ltac:(lia)
                DSF Am_S
                ltac:(unfold amem_rng, SHB, HIGHMEM_LO in *; lia)
                ltac:(apply (ib_fslot v M); [exact Hfr | unfold ib_fslots; cbn [In]; repeat (first [left; reflexivity | right])])
                ltac:(apply (shz0_cell s6a_segs M S 7176); [lia | lia | lia | exact ZS | lia])
                ltac:(apply (ib_fslot v M); [exact Hfr | unfold ib_fslots; cbn [In]; repeat (first [left; reflexivity | right])])
                ltac:(apply (shz0_cell s6a_segs M S 7176); [lia | lia | lia | exact ZS | lia])
                ltac:(apply (ib_fslot v M); [exact Hfr | unfold ib_fslots; cbn [In]; repeat (first [left; reflexivity | right])])
                ltac:(apply (shz0_cell s6a_segs M S 7176); [lia | lia | lia | exact ZS | lia])
                ltac:(apply (ib_fslot v M); [exact Hfr | unfold ib_fslots; cbn [In]; repeat (first [left; reflexivity | right])])
                ltac:(apply (ib_fslot v M); [exact Hfr | unfold ib_fslots; cbn [In]; repeat (first [left; reflexivity | right])])
                ltac:(apply (ib_fslot v M); [exact Hfr | unfold ib_fslots; cbn [In]; repeat (first [left; reflexivity | right])])
                ltac:(apply (ib_fslot v M); [exact Hfr | unfold ib_fslots; cbn [In]; repeat (first [left; reflexivity | right])])
                ltac:(apply (ib_fslot v M); [exact Hfr | unfold ib_fslots; cbn [In]; repeat (first [left; reflexivity | right])])
                Swp Sws ltac:(intros x Hx; apply (bm_map_S _ _ _ _ HM); lia)
                (fp_frame472 v RNG FP C) (fp_S v RNG FP) (fp_shS v RNG FP C))
      as (R1 & MS1 & R1_10 & R1_11 & R1_12 & R1_1 & R1_19 & R1_21 & FR1).
    set (M1 := wbytes M (zw (S + 76)) (Z_to_le_bytes 4 ws)) in *.
    assert (RET : ret_ok (zw sto_OR)) by (unfold sto_OR, ret_ok, v_jalr, jalr_tgtZ; apply bv_eq; vm_compute; reflexivity).
    assert (CwS : forall a n vv, cell s6a_segs M a n vv -> 0 <= a -> a + Z.of_nat n <= 2 ^ 64 ->
                  (a + Z.of_nat n <= S + 76 \/ S + 80 <= a) -> cell s6a_segs M1 a n vv).
    { intros a n vv Hc H1 H2 H3. subst M1. apply cell_write_other; [exact Hc | ..]; rewrite ?length_Z_to_le_bytes; lia. }
    destruct (bm_ctx _ _ _ _ HM) as (Cinp & Cinn & Csrv & Ctot & Ccal & Cstp & Chh).
    assert (Zw0 : shz0 s6a_segs M W (bc_WN v)) by (apply shz_shz0; [lia | lia | exact W8 | exact Zw]).
    assert (ShS : forall y, shadow_of W <= y < shadow_of W + Z.of_nat (nshz W (bc_WN v)) -> ~ (S + 76 <= y < S + 80)).
    { intros y Hy Hin. apply (no_shadow_in S 7176 W (bc_WN v) y Am_S Am_W ltac:(lia) ltac:(lia) Hy). }
    assert (ShC : forall y, shadow_of CP <= y < shadow_of CP + Z.of_nat (nshz CP 48) -> ~ (S + 76 <= y < S + 80)).
    { intros y Hy Hin. apply (no_shadow_in S 7176 CP 48 y Am_S Am_P ltac:(lia) ltac:(lia) Hy). }
    assert (A1 : agree_out [(S + 76, 4)] M M1).
    { subst M1. apply agree_out_wbytes; [apply agree_out_refl | lia | rewrite length_Z_to_le_bytes; lia |].
      intros x Hx. cbn [in_franges]. rewrite length_Z_to_le_bytes in Hx. cbn in Hx. lia. }
    (* the shadow ranges out()'s run checks, apart from its writes *)
    assert (Sc : forall y, shadow_of CP <= y < shadow_of CP + Z.of_nat (nshz CP 48) ->
                  ~ (CSP - 16384 <= y < CSP - 16384 + 16384) /\ ~ (CP <= y < CP + 48)).
    { intros y Hy. split.
      - intros Hin. apply (ShadowSym.shadow_rng_apart (CSP - 16384) 16384 CP 48 Am_C Am_P ltac:(lia) y Hy). left. exact Hin.
      - intros Hin. apply (ShadowSym.shadow_rng_apart CP 48 CP 48 Am_P Am_P ltac:(lia) y Hy). left. exact Hin. }
    assert (Swp' : forall y, shadow_of W <= y < shadow_of W + Z.of_nat (nshz W (bc_WN v)) ->
                  ~ (CSP - 16384 <= y < CSP - 16384 + 16384) /\ ~ (CP <= y < CP + 48)).
    { intros y Hy. split.
      - intros Hin. apply (ShadowSym.shadow_rng_apart (CSP - 16384) 16384 W (bc_WN v) Am_C Am_W ltac:(lia) y Hy). left. exact Hin.
      - intros Hin. apply (ShadowSym.shadow_rng_apart CP 48 W (bc_WN v) Am_P Am_W ltac:(lia) y Hy). left. exact Hin. }
    pose proof (nshz_pos CP 48 ltac:(lia) ltac:(lia)) as NC. pose proof (nshz_pos W (bc_WN v) ltac:(lia) ltac:(lia)) as NW.
    assert (D4 : hd (shadow_of CP + Z.of_nat (nshz CP 48) <= CSP - 8 \/ CSP <= shadow_of CP)). unfold hd.
    { pose proof (ptw_iv (shadow_of CP) (Z.of_nat (nshz CP 48)) (CSP - 16384) 16384 ltac:(lia) ltac:(lia)
                    (fun y Hy => proj1 (Sc y Hy))). lia. }
    assert (D5 : hd (shadow_of CP + Z.of_nat (nshz CP 48) <= CP \/ CP + 48 <= shadow_of CP)). unfold hd.
    { pose proof (ptw_iv (shadow_of CP) (Z.of_nat (nshz CP 48)) CP 48 ltac:(lia) ltac:(lia)
                    (fun y Hy => proj2 (Sc y Hy))). lia. }
    assert (D6 : hd (shadow_of W + Z.of_nat (nshz W (bc_WN v)) <= CSP - 8 \/ CSP <= shadow_of W)). unfold hd.
    { pose proof (ptw_iv (shadow_of W) (Z.of_nat (nshz W (bc_WN v))) (CSP - 16384) 16384 ltac:(lia) ltac:(lia)
                    (fun y Hy => proj1 (Swp' y Hy))). lia. }
    assert (D7 : hd (shadow_of W + Z.of_nat (nshz W (bc_WN v)) <= CP \/ CP + 48 <= shadow_of W)). unfold hd.
    { pose proof (ptw_iv (shadow_of W) (Z.of_nat (nshz W (bc_WN v))) CP 48 ltac:(lia) ltac:(lia)
                    (fun y Hy => proj2 (Swp' y Hy))). lia. }
    destruct (ib_out_run RNG M1 R1 CSP CP W ws W (bc_WN v) (is_window (w_s (b_w b))) (b_o b) (zw sto_OR)
                R1_10 R1_11 R1_12 R1_1 RET ltac:(keepr; exact F2) ltac:(lia) CC3 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)
                ltac:(lia) CC'3 Hto Hca Hhh Hwb
                ltac:(apply CwS; [exact Ctot | lia | lia | unfold hd in DSC; lia])
                ltac:(apply CwS; [exact Ccal | lia | lia | unfold hd in DSC; lia])
                ltac:(apply CwS; [exact Cstp | lia | lia | unfold hd in DSC; lia])
                ltac:(apply CwS; [exact Chh | lia | lia | unfold hd in DSC; lia])
                ltac:(intros j Hj; apply CwS; [apply Swin; lia | lia | lia | unfold hd in DSW; lia])
                ltac:(apply CwS; [exact G1s | unfold A_SHGOT; lia | unfold A_SHGOT; lia | unfold A_SHGOT; lia])
                ltac:(apply CwS; [exact G2s | unfold A_SHVAR; lia | unfold A_SHVAR; lia | unfold A_SHVAR; lia])
                ltac:(eapply shz0_agree; [exact A1 | intros y Hy Hin; cbn [in_franges] in Hin; destruct Hin as [Hin|[]];
                                          exact (ShC y Hy ltac:(lia)) | exact Zc])
                ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)
                ltac:(eapply shz0_agree; [exact A1 | intros y Hy Hin; cbn [in_franges] in Hin; destruct Hin as [Hin|[]];
                                          exact (ShS y Hy ltac:(lia)) | exact Zw0])
                DCs ltac:(unfold hd in DWs; lia) ltac:(unfold hd in DCW; lia) D4 D5 D6 D7
                ltac:(intros x Hx; subst M1; apply wbytes_grows, (bm_map_cs _ _ _ _ HM); lia)
                ltac:(intros x Hx; subst M1; apply wbytes_grows, (bm_map_C _ _ _ _ HM); lia)
                (fp_cstk16 v RNG FP C) (fp_CP v RNG FP) (fp_img v RNG FP) (fp_shCP v RNG FP C)
                (fp_W v RNG FP) (fp_shW v RNG FP))
      as (R2 & M2 & MS2 & R2_10 & R2_2 & FR2 & Ct2 & Cc2 & Cs2 & Ch2 & G2 & E2).
    cbv zeta in R2_10, Ct2, Cc2, Cs2, Ch2.
    pose proof (ibmem_room v C b p0 I0 M M2
                  (fst (ZArmsGen.ib_out (b_o b) (arr_slice (is_window (w_s (b_w b))) 0 ws)))
                  HM ltac:(lia) G2 E2 Ct2 Cc2 Cs2 Ch2) as HM2.
    assert (MF2 : ib_mframe v M M2).
    { apply (ib_mframe_trans v M M1 M2); [subst M1; mfr 3|].
      split; [exact G2|]. intros x X1 X2 X3 X4 X5 X6 X7 X8. apply E2.
      - intros H. apply X3. unfold IB_CSTK in *. lia.
      - intros H. apply X7. left. lia.
      - intros H. apply X7. right. exact H. }
    assert (A2 : agree_out [(CSP - 8, 8); (CP + 16, 20); (CP + 40, 8)] M1 M2).
    { intros x Hx. cbn [in_franges] in Hx. apply E2; lia. }
    assert (Clen2 : cell s6a_segs M2 (S + 108) 4 (is_length (w_s (b_w b)))).
    { eapply cell_agree_out; [exact A2 | intros x Hx Hin; cbn [in_franges] in Hin; cbn [Z.of_nat Pos.of_succ_nat Pos.succ] in Hx;
                              unfold hd in DSC; destruct Hin as [Hin|[Hin|[Hin|[]]]]; pose proof (proj1 (bx_d_sS v C x ltac:(lia))); lia
                             | lia | cbn [Z.of_nat Pos.of_succ_nat Pos.succ]; lia |].
      apply CwS; [exact Clen | lia | cbn [Z.of_nat Pos.of_succ_nat Pos.succ]; lia | cbn [Z.of_nat Pos.of_succ_nat Pos.succ]; lia]. }
    rewrite (room_flush b L0). cbv zeta. fold ws.
    destruct (snd (ZArmsGen.ib_out (b_o b) (arr_slice (is_window (w_s (b_w b))) 0 ws))) eqn:Est;
      try rewrite Est in R2_10.
    - (* out() said stop *)
      assert (C472 : cell s6a_segs M2 (FA + 472) 8 (bc_NF v + 32)).
      { pose proof (bm_fr _ _ _ _ HM2) as Hfr2.
        apply (ib_fslot v M2); [exact Hfr2 | unfold ib_fslots; cbn [In]; repeat (first [left; reflexivity | right])]. }
      destruct (sto_or_stop RNG M2 R2 FA (bc_NF v) ws 1 R2_10 ltac:(lia) ltac:(lia) ltac:(keepr; exact F9)
                  ltac:(keepr; exact R1_21)
                  ltac:(lia) ltac:(lia) ltac:(lia) C472
                  ltac:(intros x Hx; apply G2; subst M1; apply wbytes_grows, (bm_map_f _ _ _ _ HM); lia)
                  (fp_frame472 v RNG FP C))
        as (R3 & MS3 & R3_10 & R3_18 & R3_17 & FR3).
      exists R3, (wbytes M2 (zw (FA + 376)) (Z_to_le_bytes 8 ws)), pcb_leave.
      split; [exact (mstepsF_trans s6a_segs RNG _ _ _ MS1 (mstepsF_trans s6a_segs RNG _ _ _ MS2 MS3))|].
      split; [eapply (ib_mframe_trans v); [exact MF2 | mfr 0]|].
      split; [reflexivity|].
      split; [exists I0, p0; exact (ibmem_ret v _ _ _ I0 _ Z_BUF_ERROR (ibmem_f400 v _ _ _ ws C HM2))|].
      split; [unfold IBFIX; keepr; rewrite R2_2; keepr;
              destruct HF as (_ & HF8 & HF9 & HF23 & HF3 & HF4); repeat split; first [reflexivity | assumption]|].
      split.
      { unfold IBVARSL, room_w. cbn [b_w set_ret w_r wset_r irset_ret irset_left irset_put ir_have].
        split; [keepr; exact G24 | exact R3_17]. }
      cbn [b_w set_ret room_w w_r wset_r irset_ret irset_left irset_put ir_left ir_ret].
      split; [apply cell_write_same; lia|].
      split; [exact R3_10 | exact R3_18].
    - (* out() went on *)
      assert (C472 : cell s6a_segs M2 (FA + 472) 8 (bc_NF v + 32)).
      { pose proof (bm_fr _ _ _ _ HM2) as Hfr2.
        apply (ib_fslot v M2); [exact Hfr2 | unfold ib_fslots; cbn [In]; repeat (first [left; reflexivity | right])]. }
      destruct (sto_or_ok RNG M2 R2 FA (bc_NF v) (is_length (w_s (b_w b))) (ir_have (w_r (b_w b))) ws R2_10
                  ltac:(keepr; exact F9) ltac:(keepr; exact G24) ltac:(keepr; exact G20) ltac:(keepr; exact R1_21)
                  ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) C472 (fp_frame472 v RNG FP C))
        as (R3 & MS3 & R3_20 & R3_10 & R3_17 & FR3).
      exists R3, M2, sto_M.
      split; [exact (mstepsF_trans s6a_segs RNG _ _ _ MS1 (mstepsF_trans s6a_segs RNG _ _ _ MS2 MS3))|].
      split; [exact MF2|].
      split; [reflexivity|]. split; [exists I0; exact HM2|].
      split; [unfold IBFIXL; keepr; rewrite R2_2; keepr; split; [reflexivity | exact (proj2 HF)]|].
      split.
      { unfold STOREGSM, room_w. cbn [b_w w_s w_r iset_whave is_length irset_left irset_put ir_have ir_put ir_left].
        rewrite Z.add_0_r.
        split; [keepr; exact R1_19|]. split; [keepr; exact G24|]. split; [keepr; exact R1_21|].
        split; [exact R3_20|]. split; [keepr; exact G18 | exact R3_17]. }
      unfold room_w. cbn [b_w w_s w_r iset_whave is_length irset_left irset_put ir_left].
      split; [exact Clen2 | lia].
  Qed.
End Room.
End FXG.
