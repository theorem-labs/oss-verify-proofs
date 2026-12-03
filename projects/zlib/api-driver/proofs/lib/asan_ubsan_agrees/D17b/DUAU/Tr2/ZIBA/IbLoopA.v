(*            (shared C5               , rules                ):                             ,                 11-15 text                          (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* BOTH-image text Both/ZIBA/IbLoopA.v (unit-d (               ),           ; OWNERS: unit-d; on the crit-26 path):
   the both port of ZIBA/IbLoopA.v over       's both J6BA arms. RE-STATED to the both register roles and frame
   (Both J6BA/IbCtx6a, IbArmL6a second edition, IbA_FrSa):
   - left's frame cell is FA + 376 (ASan FA + 392) in TAB, head_inv, arm_inv, left_slot and ib_loopA's post;
   - arm_inv's LEN entry (TABLE's fall into LEN) holds IBFIX and x27 / x19 / x12 = (S + 108 / 120 / 136) >> 3,
     x17 = NF + 32, x28 = 2 (ASan: x20 = (S + 108) >> 3, x26 = the in() pointer);
   - at inf_leave ret is in x10 and its END-twin in x18 (ASan x19 / x24);
   - the dispatch is the both IbDisp6a.ib_disp (its cells FA + 368 / 384 / 392 / 408 / 440 / 464, the state's shadow).
   The template's comments below describe the ASan image. *)
(*            (ZIB_A, the loop,           ): inflateBack's for (;;) on the dsl ASan image, the ASan twin of
   J6BP/IbLoop6p, over g-residue's J6BA arms. A trip starts at an arm's entry: the dispatch head (IbDisp6a.ib_disp)
   stores left to frame 400 and jumps there, or TABLE falls into LEN's arm. The heap record HP (at the top:
   ItRec6a.itb_mem with the fake frame's flag pointer) is carried through every trip: an arm that keeps ib_mframe keeps
   it (HP_mf); TABLE, which calls inflate_table (scratch frame SCR), gives it back in its post. TABLE's arm is a Section
   hypothesis in that form (       's revision, asked        /       ); every other arm is g-residue's proof.
   zlib 1.4 (unit-d           ): left's frame slot is FA + 392, and the head spills it there before pcb_disp, so the
   head invariant carries that cell and the dispatch (IbDisp6a.ib_disp) leaves memory as it is; at an arm's entry
   s4 = (S + 108) >> 3 and s10 = the in() pointer (IBARM, or TABLE's fall into LEN); at inf_leave ret is in s3 and its
   END-twin in s8, and s6 = strm (IBFIX: the "IBFIX set", IbCtx6a.ib_arm_post). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState InflateArms InfBack InflateInv
  InfBackMu InfBackX InfBackFuelInst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowE1.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Callee6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require ZArmsGen.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbLib6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbFp6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbMem6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbFscr6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbDisp6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_FrSa. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbArmL6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_Sto11a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_Sto12a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_Type7a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_Donea. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_LenInva. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_LenArmCa.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require IbIn6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require IbMcF6a.
Import ListNotations.
Local Open Scope Z_scope.
#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.
Section LoopA.
  Variable v : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.ibcv.
  Hypothesis C : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.ibctx v.
  Variable RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint.
  Hypothesis FP : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbFp6a.IBFP v RNG.
  Hypothesis WN32 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.bc_WN v = 32768.
  Hypothesis AMEMCPY : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbMcF6a.asan_memcpy_run6aM.
  Hypothesis XINV : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBackX.back_step_xinv_stmt.
  Variable HP : (word -> option byte) -> Prop.
  Hypothesis HP_mf : forall M M', HP M -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.ib_mframe v M M' -> HP M'.
  Variable SCR : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.franges.
  Local Abbreviation sp := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.bc_sp v). Local Abbreviation FA := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.fa_of (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.bc_sp v)). Local Abbreviation S := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.bc_S v).
  Local Abbreviation CP := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.bc_CP v).

  (** TABLE's arm, HP given back at every end (       's tab_stepL with HP in the BOut end) *)
  Hypothesis TAB : forall (b : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.ibst) (I0 : Z) (R : bvmap 5 word) (M : word -> option byte),
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.IBMEM v b I0 M -> HP M -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.IBARM v R -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.IBVARS v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b) R ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (FA + 376) 8 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_left (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b))) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_mode (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_s (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b)) = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.TABLE ->
    0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_bits (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b)) < 64 -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_hold (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b)) < 2 ^ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_bits (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b)) ->
    0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_have (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b)) < 2 ^ 31 -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_left (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b)) < 2 ^ 63 ->
    (forall j, 0 <= j < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_have (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b)) ->
               0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ic_input (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_c (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b))) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_next (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b)) + j) < 256) ->
    (forall j, 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_of_list (snd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_i b))) j < 256) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zlength (snd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_i b)) < 2 ^ 31 ->
    snd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ZArmsGen.ib_in (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_i b)) = [] ->
    exists R' M' pc', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.pcb_arm OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.TABLE)) M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw pc') M' OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_FrSa.ib_arm_postLS v SCR (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.back_step OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ZArmsGen.ib_in OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ZArmsGen.ib_out b) M R' M' pc' /\ HP M'.

  (** at the dispatch head *)
  Definition head_inv (b : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.ibst) (I0 : Z) (R : bvmap 5 word) (M : word -> option byte) : Prop :=
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.IBMEM v b I0 M /\ HP M /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.IBHEAD v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b) R /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.IBVARS v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b) R /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBackMu.bk_finv b /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBackX.bk_xinv b
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (FA + 376) 8 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_left (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b))).

  (** at an arm's entry: from the dispatch (IBARM), or LEN's entry from TABLE *)
  Definition arm_inv (b : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.ibst) (I0 : Z) (R : bvmap 5 word) (M : word -> option byte) : Prop :=
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.IBMEM v b I0 M /\ HP M /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.IBVARS v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b) R /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (FA + 376) 8 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_left (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b)))
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBackMu.bk_finv b /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBackX.bk_xinv b
    /\ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.IBARM v R \/ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_mode (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_s (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b)) = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.LEN /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.IBFIX v R
                      /\ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 27 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (Z.shiftr (S + 108) 3) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 19 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (Z.shiftr (S + 120) 3)
                          /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 12 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (Z.shiftr (S + 136) 3)
                          /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 17 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.bc_NF v + 32) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 28 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw 2))).

  Lemma back_mu_nonnegA : forall b, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBackMu.bk_finv b -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBackMu.back_mu b.
  Proof using.
    intros b F. unfold bk_finv in F. cbv zeta in F. destruct F as (Fh0 & _ & Fb & _).
    pose proof (zlength_nonneg (snd (b_i b))) as Zn.
    assert (Hp : 0 <= back_pend b) by (unfold back_pend; destruct (fst (b_i b)); lia).
    unfold back_mu. destruct (_ || _); lia.
  Qed.

  Lemma sa_of_invA : forall b, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBackMu.bk_finv b -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBackX.bk_xinv b -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_Sto11a.SA v b.
  Proof using WN32.
    intros b F X. unfold bk_finv in F. unfold bk_xinv in X. cbv zeta in F, X.
    destruct F as (Fh0 & Fhp & Fb & Fh & Fnx & Fin & Fbs & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Fp & Fl & Fpl & _).
    destruct X as (Xws & Xwl & Xwb & _ & Xbl & Xt & Xc & Xh & _).
    pose proof (zlength_nonneg (snd (b_i b))) as Zn.
    assert (Hp : 0 <= back_pend b) by (unfold back_pend; destruct (fst (b_i b)); lia).
    unfold SA. repeat apply conj; try lia.
    - intros j Hj. apply Xwb.
    - intros j Hj. apply Fin. lia.
    - exact Fbs.
  Qed.

  (** one store into left's slot keeps the memory relation and HP (zlib 1.4: the slot is FA + 392; the arms' walks
      back to the head make that store; both: FA + 376) *)
  Lemma left_slot : forall (b : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.ibst) (I0 : Z) (M : word -> option byte) (x : Z),
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.IBMEM v b I0 M -> HP M ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.IBMEM v b I0 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes M (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (FA + 376)) (Z_to_le_bytes 8 x)) /\ HP (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes M (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (FA + 376)) (Z_to_le_bytes 8 x))
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.ib_mframe v M (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes M (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (FA + 376)) (Z_to_le_bytes 8 x)).
  Proof using C HP_mf.
    intros b I0 M x HM HPM.
    pose proof (bx_sp v C) as (Csp1 & Csp2 & Csp3 & Csp4). pose proof (fa_of_bounds sp) as (Fa1 & Fa2).
    unfold IB_SAVE in *.
    assert (MF : ib_mframe v M (wbytes M (zw (FA + 376)) (Z_to_le_bytes 8 x))).
    { split; [intros y Hy; apply wbytes_grows, Hy|].
      intros y Y1 _ _ _ _ _ _ _. rewrite wbytes_inside; rewrite ?length_Z_to_le_bytes; try lia; reflexivity. }
    split; [| split; [exact (HP_mf M _ HPM MF) | exact MF]].
    apply (ibmem_fscr v C b I0 M 376 x HM); [lia | lia | right; lia|].
    intros o' c Hin. unfold ib_fslots in Hin. cbn [In] in Hin.
    repeat (destruct Hin as [Hin|Hin]; [injection Hin as <- _; lia|]). contradiction.
  Qed.

  Local Ltac fs_in := unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.ib_fslots; cbn [In]; repeat (first [left; reflexivity | right]).

  (** the dispatch: from the head to the mode's arm (zlib 1.4: memory unchanged; left is already in frame 392) *)
  Lemma disp_step : forall (b : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.ibst) (I0 : Z) (R : bvmap 5 word) (M : word -> option byte),
    head_inv b I0 R M ->
    exists R' M', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.pcb_disp) M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
                    (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.pcb_arm (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_mode (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_s (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b))))) M' OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.ib_mframe v M M' /\ arm_inv b I0 R' M'.
  Proof using C FP.
    intros b I0 R M (HM & HPM & HH & HV & Fb & Xb & CL).
    pose proof (bx_sp v C) as (Csp1 & Csp2 & Csp3 & Csp4). pose proof (bx_S v C) as (CS1 & CS2 & CS3).
    pose proof (fa_of_bounds sp) as (Fa1 & Fa2). unfold IB_SAVE in *.
    assert (RO : RODA_HI <= AddrAU.img_hi) by (apply Z.leb_le; vm_compute; reflexivity).
    pose proof (bx_am v C) as (_ & _ & _ & _ & Am_S & _).
    assert (S47 : S + 7176 <= 2 ^ 47) by (clear - Am_S; unfold amem_rng, SHB, HIGHMEM_LO in Am_S; lia).
    pose proof (bm_fr _ _ _ _ HM) as Hfr.
    pose proof (bm_sh _ _ _ _ HM) as (_ & _ & SZS & _).
    pose proof Fb as Fb'. unfold bk_finv in Fb'. cbv zeta in Fb'.
    destruct Fb' as (_ & _ & _ & _ & _ & _ & _ & Fm & _ & _ & _ & _ & _ & _ & Ws & _ & _ & Fp & Fl & Fpl & _).
    (* both: IBHEAD = IBFIX, x17 = NF + 32, x28 = 2; IBFIX = x2 / x8 / x9 / x23, x3, x4 *)
    destruct HH as (HF & H17 & H28).
    pose proof HF as (F2 & F8 & F9 & F23 & F3 & F4).
    (* both: the dispatch reads the frame cells 384 / 392 / 368 / 464 / 440 / 408 and the state's mode *)
    destruct (ib_disp RNG (is_mode (w_s (b_w b))) R M FA S Fm (bm_rod _ _ _ _ HM) F9
                ltac:(lia) Fa2 ltac:(lia)
                ltac:(apply (ib_fslot v M); [exact Hfr | fs_in]) SZS
                ltac:(apply (ib_fslot v M); [exact Hfr | fs_in]) (bm_mode _ _ _ _ HM)
                ltac:(apply (ib_fslot v M); [exact Hfr | fs_in]) ltac:(apply (ib_fslot v M); [exact Hfr | fs_in])
                ltac:(apply (ib_fslot v M); [exact Hfr | fs_in]) ltac:(apply (ib_fslot v M); [exact Hfr | fs_in])
                (fp_frame472 v RNG FP C) (fp_S v RNG FP) (fp_shS v RNG FP C) (fp_img _ _ FP))
      as (R' & MS & R27 & R19 & R12 & R10 & R18 & FR).
    exists R', M.
    split; [exact MS|]. split; [apply ib_mframe_refl|].
    unfold arm_inv. split; [exact HM|]. split; [exact HPM|].
    split; [unfold IBVARS in *; cbv zeta in *; rewrite !FR by reflexivity; exact HV|].
    split; [exact CL|].
    split; [exact Fb|]. split; [exact Xb|].
    left. unfold IBARM. split; [unfold IBFIX; rewrite !FR by reflexivity; repeat split; assumption|].
    split; [exact R27|]. split; [exact R19|]. split; [exact R12|]. split; [exact R10|]. split; [exact R18|].
    split; rewrite FR by reflexivity; assumption.
  Qed.

  (** one trip: the mode's arm, from its entry, against back_step *)
  Lemma trip : forall (b : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.ibst) (I0 : Z) (R : bvmap 5 word) (M : word -> option byte),
    arm_inv b I0 R M ->
    exists R' M' pc',
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.pcb_arm (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_mode (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_s (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b))))) M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw pc') M' OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_FrSa.ib_arm_postLS v SCR (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.back_step OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ZArmsGen.ib_in OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ZArmsGen.ib_out b) M R' M' pc' /\ HP M'.
  Proof using AMEMCPY C FP HP_mf TAB WN32.
    intros b I0 R M (HM & HPM & HV & CL & Fb & Xb & HR).
    pose proof Fb as Fb'. unfold bk_finv in Fb'. cbv zeta in Fb'.
    destruct Fb' as (Fh0 & Fhp & Fbb & Fh & Fnx & Fin & Fbs & Fm & _ & _ & _ & _ & _ & _ & Ws & _ & _ & Fp & Fl & Fpl & _).
    pose proof Xb as Xb'. unfold bk_xinv in Xb'. cbv zeta in Xb'.
    destruct Xb' as (_ & _ & _ & _ & Xbl & _ & _ & _ & Xin & Xla & _).
    assert (Hp : 0 <= back_pend b) by (unfold back_pend; destruct (fst (b_i b)); pose proof (zlength_nonneg (snd (b_i b))); lia).
    assert (Hlf : 0 <= ir_left (w_r (b_w b)) < 2 ^ 63) by lia.
    assert (Hhv : 0 <= ir_have (w_r (b_w b)) < 2 ^ 31) by lia.
    assert (Hinb : forall j, 0 <= j < ir_have (w_r (b_w b)) ->
                   0 <= arr_get (ic_input (w_c (b_w b))) (ir_next (w_r (b_w b)) + j) < 256)
      by (intros j Hj; apply Fin; lia).
    assert (NL : is_mode (w_s (b_w b)) <> LEN -> IBARM v R).
    { intros Hne. destruct HR as [HA | (HmL & _)]; [exact HA | contradiction]. }
    (* both: LEN's entry facts, from IBARM (less x10 = x18 = -2) or from TABLE's fall *)
    assert (HFL : IBFIX v R /\ (getr R 27 = zw (Z.shiftr (S + 108) 3) /\ getr R 19 = zw (Z.shiftr (S + 120) 3)
                                /\ getr R 12 = zw (Z.shiftr (S + 136) 3)
                                /\ getr R 17 = zw (bc_NF v + 32) /\ getr R 28 = zw 2)).
    { destruct HR as [(HF & H27 & H19 & H12 & _ & _ & H17 & H28) | (_ & HF & HL)];
        [split; [exact HF | repeat split; assumption] |].
      split; assumption. }
    destruct Fm as [Hm | [Hm | [Hm | [Hm | [Hm | Hm]]]]]; rewrite Hm.
    - pose proof (NL ltac:(rewrite Hm; unfold TYPE, LEN; lia)) as HA.
      (* zlib 1.4: TYPE's arm also takes put's bound (a2 = W + put through the switch) *)
      assert (Hput : 0 <= ir_put (w_r (b_w b)) <= bc_WN v).
      { pose proof (sa_of_invA b Fb Xb) as (_ & SA2 & SA3 & SA4 & SA5 & SA6 & _). lia. }
      destruct (type_arm v C RNG FP b I0 R M HM HA HV CL Hm ltac:(destruct Xla as [E|E]; rewrite E; lia) Fbb Fh Hlf Hinb Fbs Xbl
                  Hput)
        as (R' & M' & pc' & MS & P).
      exists R', M', pc'. split; [exact MS|].
      split; [left; exact (ib_arm_postS_of v SCR _ M R' M' pc' P) | exact (HP_mf M M' HPM (proj1 P))].
    - pose proof (NL ltac:(rewrite Hm; unfold STORED, LEN; lia)) as HA.
      destruct (sto_arm v C RNG FP AMEMCPY b I0 R M HM HA HV CL Hm Fbb Fh (sa_of_invA b Fb Xb))
        as (R' & M' & pc' & MS & P).
      exists R', M', pc'. split; [exact MS|].
      split; [left; exact (ib_arm_postS_of v SCR _ M R' M' pc' P) | exact (HP_mf M M' HPM (proj1 P))].
    - pose proof (NL ltac:(rewrite Hm; unfold TABLE, LEN; lia)) as HA.
      exact (TAB b I0 R M HM HPM HA HV CL Hm Fbb Fh Hhv Hlf Hinb Fbs Xbl
               ltac:(destruct Xin as [E | (Ht & _)]; [exact E | rewrite Hm in Ht; unfold TABLE, TYPE in Ht; lia])).
    - destruct HFL as (HF & H25).
      destruct (len_arm_closedA v C RNG FP WN32 b I0 R M HM HF H25 HV Hm CL Fb Xb) as (R' & M' & pc' & MS & P).
      exists R', M', pc'. split; [exact MS|].
      split; [left; exact (ib_arm_postS_of v SCR _ M R' M' pc' P) | exact (HP_mf M M' HPM (proj1 P))].
    - pose proof (NL ltac:(rewrite Hm; unfold DONE, LEN; lia)) as HA.
      destruct (done_arm v RNG b I0 R M HM HA HV CL Hm) as (R' & M' & pc' & MS & P).
      exists R', M', pc'. split; [exact MS|].
      split; [left; exact (ib_arm_postS_of v SCR _ M R' M' pc' P) | exact (HP_mf M M' HPM (proj1 P))].
    - pose proof (NL ltac:(rewrite Hm; unfold BAD, LEN; lia)) as HA.
      destruct (bad_arm v RNG b I0 R M HM HA HV CL Hm) as (R' & M' & pc' & MS & P).
      exists R', M', pc'. split; [exact MS|].
      split; [left; exact (ib_arm_postS_of v SCR _ M R' M' pc' P) | exact (HP_mf M M' HPM (proj1 P))].
  Qed.

  (** the loop: trips until the first BOut, at inf_leave *)
  Lemma ib_loopA : forall (n : nat) (Fu : Z) (b : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.ibst) (I0 : Z) (R : bvmap 5 word) (M : word -> option byte),
    arm_inv b I0 R M -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBackMu.back_mu b < Z.of_nat n -> Z.of_nat n <= Fu ->
    exists R' M' bp b' I1 p',
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.pcb_arm (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_mode (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_s (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b))))) M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.pcb_leave) M' OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_FrSa.ib_mframeS v SCR M M' /\ HP M'
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.back_loop OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ZArmsGen.ib_in OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ZArmsGen.ib_out Fu b = b'
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBackMu.bk_finv bp /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBackX.bk_xinv bp /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.back_step OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ZArmsGen.ib_in OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ZArmsGen.ib_out bp = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.BOut bool b'
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.IBMEM v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.bput b' p') I1 M' /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.IBFIX v R' /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.IBVARSL v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b') R'
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M' (FA + 376) 8 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_left (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b')))
      (* both: ret in x10, its END-twin in x18 (IbA_FrSa.ib_arm_postS) *)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_ret (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b')))
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 18 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (if OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_ret (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b')) =? OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.Z_STREAM_END then OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.Z_BUF_ERROR else OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_ret (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b'))).
  Proof using AMEMCPY C FP HP_mf TAB WN32 XINV.
    induction n as [|n IH]; intros Fu b I0 R M HI Hmu HFu.
    { exfalso. destruct HI as (_ & _ & _ & _ & Fb & _). pose proof (back_mu_nonnegA b Fb). lia. }
    destruct (trip b I0 R M HI) as (R1 & M1 & pc1 & MS1 & P & HP1).
    pose proof HI as (HM & HPM & HV & CL & Fb & Xb & HR).
    unfold back_loop. rewrite iterZ_step by lia.
    destruct (back_step ZArmsGen.ib_in ZArmsGen.ib_out b) as [x b1 | b1] eqn:EB.
    - destruct (back_step_fuel b b1 x Fb EB) as (Fb1 & Hmu1).
      pose proof (XINV b b1 x Fb Xb EB) as Xb1.
      destruct P as [(MF1 & P) | (Hpc & MF1 & P)].
      + (* back at the dispatch head *)
        destruct P as (-> & (I1 & HM1) & HH1 & HV1 & CL1).
        destruct (disp_step b1 I1 R1 M1 (conj HM1 (conj HP1 (conj HH1 (conj HV1 (conj Fb1 (conj Xb1 CL1)))))))
          as (R2 & M2 & MSd & MF2 & HI2).
        destruct (IH (Fu - 1) b1 I1 R2 M2 HI2 ltac:(lia) ltac:(lia))
          as (R' & M' & bp & b' & I2 & p' & MS & MF & HP' & EL & Fbp & Xbp & EBp & POST).
        exists R', M', bp, b', I2, p'.
        split; [exact (mstepsF_trans s6a_segs RNG _ _ _ MS1 (mstepsF_trans s6a_segs RNG _ _ _ MSd MS))|].
        split; [exact (ib_mframeS_trans v SCR _ _ _ MF1 (ib_mframeS_trans_l v SCR _ _ _ MF2 MF))|].
        split; [exact HP'|]. split; [unfold back_loop in EL; exact EL|].
        split; [exact Fbp|]. split; [exact Xbp|]. split; [exact EBp | exact POST].
      + (* TABLE's fall into LEN's arm *)
        subst pc1. destruct P as ((I1 & HM1) & HF1 & HV1 & HmL & H2026 & CL1).
        destruct (IH (Fu - 1) b1 I1 R1 M1
                    (conj HM1 (conj HP1 (conj HV1 (conj CL1 (conj Fb1 (conj Xb1 (or_intror (conj HmL (conj HF1 H2026)))))))))
                    ltac:(lia) ltac:(lia))
          as (R' & M' & bp & b' & I2 & p' & MS & MF & HP' & EL & Fbp & Xbp & EBp & POST).
        rewrite HmL in MS.
        exists R', M', bp, b', I2, p'.
        split; [exact (mstepsF_trans s6a_segs RNG _ _ _ MS1 MS)|].
        split; [exact (ib_mframeS_trans v SCR _ _ _ MF1 MF)|].
        split; [exact HP'|]. split; [unfold back_loop in EL; exact EL|].
        split; [exact Fbp|]. split; [exact Xbp|]. split; [exact EBp | exact POST].
    - (* the first BOut: inf_leave *)
      destruct P as [(MF1 & P) | (_ & _ & P)]; [| destruct P].
      destruct P as (-> & (I1 & p' & HM1) & HF1 & HV1 & CL1 & G19 & G24).
      exists R1, M1, b, b1, I1, p'.
      split; [exact MS1|]. split; [exact MF1|]. split; [exact HP1|]. split; [reflexivity|].
      split; [exact Fb|]. split; [exact Xb|]. split; [exact EB|].
      split; [exact HM1|]. split; [exact HF1|]. split; [exact HV1|]. split; [exact CL1|]. split; [exact G19 | exact G24].
  Qed.
End LoopA.
End FXG.
