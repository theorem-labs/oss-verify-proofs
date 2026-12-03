(*            (shared C5               , rules                ):                               ,                 11-15 text                            (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* DRAFT of the both twin (b3, seat of             ): NOT BUILT, NOT REVIEWED. Made by                   from the ASan template                  (md5         ) with the patch list                            (13 patches). sto_pull_step composed over the both IbA_Sto3a / IbInS6a / IbIn6aW: STOREGS on x19 / x24 / x21 / x20 / x18 / x17 (six conjuncts; out() and its descriptor are frame cells); the refusal path through sto_ir_null (no store) and in_fail_run2 (the stub that stores left); the frame cell 472 shown on in()'s memory for sto_ir_go; left's cell FA + 376, ret x10, END-twin x18. STOREGS and sto_pull_step are RE-STATED. *)
(* ZIB_A, arm group Stored (g-residue,           ): the STORED copy loop's PULL over the walk's relation on the dsl
   ASan image (the twin of                                ): from the loop head +0x77c, input left (to the left check),
   in() serving bytes (IbInS6a.in_served_call, IbMem6a.ibmem_pull), or in() answering nothing (IbIn6a.in_null_call,
   left back to frame 400, the refusal stub, inf_leave with Z_BUF_ERROR). The loop's registers: STOREGS. *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowE1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowSym.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S Require Import InflMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require ZArmsGen.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbLib6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbMem6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbCb6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbIn6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbInS6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbPull6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_Sto1a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_Sto2a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_Sto3a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_Sto5a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_Sto6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbIn6aW.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Local Ltac keepr :=
  repeat match goal with
  | H : forall q, @?P q -> getr ?R' q = getr ?R q |- context [getr ?R' ?r] => rewrite (H r) by reflexivity
  | H : forall q, getr ?R' q = getr ?R q |- context [getr ?R' ?r] => rewrite (H r)
  end.

(* ib_mframe of one store, in ib_mframe_w's k-th allowed range (0 frame, 1 next's slot, 2 callees' stack, 3 state,
   4 z_stream, 5 / 6 ctx, 7 window) *)
Local Ltac pickr k :=
  lazymatch k with
  | 0 => left | 1 => right; left | 2 => right; right; left | 3 => do 3 right; left | 4 => do 4 right; left
  | 5 => do 5 right; left | 6 => do 6 right; left | 7 => do 7 right
  end.
Local Ltac mfr k :=
  apply ib_mframe_w; rewrite ?length_Z_to_le_bytes; [lia | lia | intros ? ?; pickr k; lia].

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

Section Pull.
  Variable v : ibcv.
  Hypothesis C : ibctx v.
  Variable RNG : footprint.
  Hypothesis FP : IBFP v RNG.
  Local Abbreviation FA := (fa_of (bc_sp v)).
  Local Abbreviation S := (bc_S v).

  (** the copy loop's registers (zlib 1.4,                        ; IbA_Sto2a / Sto3a): a2 = put, s5 = have, s3 =
      left, s8 = length, s2 = out(), s6 = out_desc (the driver's descriptor, bc_CP), s4 = the length cell's shadow
      address. At 1.3.1: s2 put, s5 have, s6 left, s9 length, s10 out_desc, s11 = S + 156, s3 the shadow. *)
  (* BOTH (b3): s3 = put, s8 = have, s5 = left, s4 = length, s2 = the length cell's shadow address, a7 = the
     address of next; out() and its descriptor are frame cells (360, 352), not registers *)
  Definition STOREGS (b : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.ibst) (R : bvmap 5 word) : Prop :=
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 19 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.bc_W v + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_put (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b))) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 24 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_have (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b)))
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 21 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_left (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b))) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 20 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_length (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_s (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b)))
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 18 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ((S + 108) / 2 ^ 3 + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 17 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.bc_NF v + 32).

  Lemma sto_pull_step : forall (b : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.ibst) (p0 I0 : Z) (R : bvmap 5 word) (M : word -> option byte),
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.IBMEM v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.bput b p0) I0 M -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.IBFIXL v R -> STOREGS b R ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (S + 108) 4 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_length (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_s (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b))) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zlength (snd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_i b)) < 2 ^ 31 ->
    0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_left (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b)) < 2 ^ 31 -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_put (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b)) <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.bc_WN v ->
    exists R1 M1 pc1, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_Sto2a.sto_C) M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw pc1) M1 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.ib_mframe v M M1 /\
      match OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.PULL OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ZArmsGen.ib_in b with
      | OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.BOk _ _ b1 => pc1 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_Sto3a.sto_O /\ (exists I1, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.IBMEM v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.bput b1 p0) I1 M1) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.IBFIXL v R1 /\ STOREGS b1 R1
          /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M1 (S + 108) 4 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_length (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_s (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b1))) /\ 0 < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_have (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b1))
          /\ (b1 = b \/ exists bs, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_i b = (false, bs) /\ bs <> [] /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_have (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b)) = 0
                                   /\ b1 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.mkB (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.refill (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b) bs) (true, bs) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_o b))
      (* zlib 1.4, "IBFIX set": the stub + 0x2750 reloads s6 = strm (`ld s6,264(s1)`), so the leave gives IBFIX *)
      | OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.BOut _ b1 => pc1 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.pcb_leave /\ (exists I1 p1, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.IBMEM v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.bput b1 p1) I1 M1) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.IBFIX v R1 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.IBVARSL v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b1) R1
          /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M1 (FA + 376) 8 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_left (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b1)))
          /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R1 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_ret (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b1)))
          /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R1 18 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (if OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_ret (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b1)) =? OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.Z_STREAM_END then OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.Z_BUF_ERROR else OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_ret (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b1)))
      end.
  Proof.
    intros b p0 I0 R M HM HF HR Clen Hz Hlf Hput.
    pose proof (bx_sp v C) as (Csp1 & Csp2 & Csp3 & Csp4). pose proof (bx_S v C) as (CS1 & CS2 & CS3).
    pose proof (bx_CP v C) as (CC1 & CC2 & CC3). pose proof (bx_NF v C) as (CNF1 & CNF2 & CNF3).
    pose proof (bx_INP v C) as (CI1 & CI2 & CI3). pose proof (bx_CSP v C) as (CC'1 & CC'2 & CC'3).
    pose proof (bx_am v C) as (Am_C & Am_F & Am_N & Am_Z & Am_S & _).
    pose proof (fa_of_bounds (bc_sp v)) as (Fa1 & Fa2). unfold IB_SAVE, IB_NFR in *.
    pose proof (bx_d_fN v C) as DfN. pose proof (bx_d_NC v C) as DNC. pose proof (bx_d_SC v C) as DSC.
    pose proof (bx_d_fC v C) as DfC. unfold IB_NFR in DfN, DNC.
    assert (CST : IB_CSTK = 16384) by reflexivity.
    assert (S47 : S + 7176 <= 2 ^ 47) by (clear - Am_S; unfold amem_rng, SHB, HIGHMEM_LO in Am_S; lia).
    assert (DSF : S + 7176 <= FA \/ FA + 504 <= S).
    { assert (P : forall x, S <= x < S + 7176 -> ~ (FA <= x < FA + (bc_sp v - FA))).
      { intros x Hx. pose proof (proj1 (proj2 (bx_d_sS v C x Hx))) as H. lia. }
      pose proof (ptw_iv S 7176 FA (bc_sp v - FA) ltac:(lia) ltac:(lia) P). lia. }
    assert (DSN : S + 7176 <= bc_NF v \/ bc_NF v + 64 <= S).
    { assert (P : forall x, S <= x < S + 7176 -> ~ (bc_NF v <= x < bc_NF v + 64)).
      { intros x Hx. pose proof (proj2 (proj2 (bx_d_sS v C x Hx))) as H. unfold IB_NFR in H. lia. }
      pose proof (ptw_iv S 7176 (bc_NF v) 64 ltac:(lia) ltac:(lia) P). lia. }
    assert (DSK : S + 7176 <= bc_CSP v - IB_CSTK \/ bc_CSP v <= S).
    { assert (P : forall x, S <= x < S + 7176 -> ~ (bc_CSP v - IB_CSTK <= x < bc_CSP v - IB_CSTK + IB_CSTK)).
      { intros x Hx. pose proof (proj1 (bx_d_sS v C x Hx)) as H. lia. }
      pose proof (ptw_iv S 7176 (bc_CSP v - IB_CSTK) IB_CSTK ltac:(lia) ltac:(lia) P). lia. }
    pose proof HF as (F2 & F8 & F9 & F23 & F3 & F4).
    pose proof HR as (G19 & G24 & G21 & G20 & G18 & G17).
    pose proof (bx_W v C) as (CW1 & CW2 & CW3).
    assert (W47 : bc_W v + bc_WN v <= 2 ^ 47).
    { pose proof (bx_am v C) as (_ & _ & _ & _ & _ & _ & Am_W & _). clear - Am_W CW1.
      unfold amem_rng, SHB, HIGHMEM_LO in Am_W; lia. }
    pose proof (bm_fr _ _ _ _ HM) as Hfr.
    pose proof (bm_inrng _ _ _ _ HM) as (Hv0 & Hv1).
    cbn [bput setput bset_w b_w w_r wset_r irset_put ir_have ir_next] in Hv0, Hv1.
    assert (Hv31 : ir_have (w_r (b_w b)) < 2 ^ 31).
    { pose proof (bx_NIN v C) as (CN1 & CN2 & CN3 & _). destruct Hv1 as [E|[E|E]]; lia. }
    destruct (Z.eq_dec (ir_have (w_r (b_w b))) 0) as [H0|H1].
    2:{ (* input left *)
        destruct (sto_c_go RNG M R (ir_have (w_r (b_w b))) G24 ltac:(lia)) as (R1 & MS & FR1).
        rewrite (pull_have b H1).
        exists R1, M, sto_O. split; [exact MS|]. split; [apply ib_mframe_refl|].
        split; [reflexivity|]. split; [exists I0; exact HM|].
        split; [unfold IBFIXL; rewrite !FR1; exact HF|].
        split; [unfold STOREGS; rewrite !FR1; exact HR|].
        split; [exact Clen|]. split; [lia | left; reflexivity]. }
    rewrite H0 in G24.
    destruct (sto_c_call RNG M R FA (bc_NF v) (bc_CP v) F9 G24 G17
                ltac:(lia) ltac:(lia) ltac:(lia)
                ltac:(apply (ib_fslot v M); [exact Hfr | unfold ib_fslots; cbn [In]; repeat (first [left; reflexivity | right])])
                ltac:(apply (ib_fslot v M); [exact Hfr | unfold ib_fslots; cbn [In]; repeat (first [left; reflexivity | right])])
                (fp_frame472 v RNG FP C))
      as (R1 & MS1 & R1_10 & R1_11 & R1_1 & FR1).
    assert (RET : ret_ok (zw sto_IR)) by (unfold sto_IR, ret_ok, v_jalr, jalr_tgtZ; apply bv_eq; vm_compute; reflexivity).
    destruct (b_i b) as [served bs] eqn:Ebi.
    destruct (list_eq_dec Z.eq_dec (snd (ZArmsGen.ib_in (served, bs))) []) as [Hn|Hn].
    - (* in() answered nothing *)
      assert (Hn' : snd (ZArmsGen.ib_in (b_i b)) = []) by (rewrite Ebi; exact Hn).
      assert (HMb : IBMEM v (bset_w (bput b p0) (b_w (bput b p0))) I0 M) by (destruct b; exact HM).
      destruct (in_null_call v C RNG FP sto_IR (bput b p0) (b_w (bput b p0)) I0 R1 M RET HMb ltac:(keepr; exact F2)
                  R1_10 R1_11 R1_1 Hn' ltac:(change (b_i (bput b p0)) with (b_i b); rewrite Ebi; exact Hz))
        as (R2 & MS2 & R2_10 & FR2).
      set (M2 := wbytes M (zw (bc_CSP v - 8)) (Z_to_le_bytes 8 (bv_unsigned (zw sto_IR)))) in *.
      assert (C472 : cell s6a_segs M2 (FA + 472) 8 (bc_NF v + 32)).
      { subst M2. apply cell_write_other;
          [apply (ib_fslot v M); [exact Hfr | unfold ib_fslots; cbn [In]; repeat (first [left; reflexivity | right])] | ..];
          rewrite ?length_Z_to_le_bytes; unfold IB_CSTK in *; cbn [Z.of_nat Pos.of_succ_nat Pos.succ]; lia. }
      destruct (sto_ir_null RNG M2 R2 FA (bc_NF v) R2_10 ltac:(keepr; exact F9) ltac:(lia) ltac:(lia) C472
                  (fp_frame472 v RNG FP C))
        as (R3 & MS3 & R3_17 & FR3).
      destruct (in_fail_run2 RNG M2 R3 (bc_NF v + 32) FA (ir_left (w_r (b_w b))) R3_17 ltac:(keepr; exact F9)
                  ltac:(keepr; exact G21) ltac:(lia) ltac:(lia) ltac:(lia)
                  ltac:(intros y Hy; subst M2; apply wbytes_grows, (bm_map_N _ _ _ _ HM); unfold IB_NFR; lia)
                  ltac:(intros y Hy; subst M2; apply wbytes_grows, (bm_map_f _ _ _ _ HM); lia)
                  (fp_nfslot v RNG FP) (fp_frame472 v RNG FP C))
        as (R4 & MS4 & R4_24 & R4_18 & R4_10 & FR4).
      set (M3 := wbytes M2 (zw (FA + 376)) (Z_to_le_bytes 8 (ir_left (w_r (b_w b))))) in *.
      assert (HM3 : IBMEM v (bput b p0) I0 M3).
      { subst M3 M2. apply (ibmem_f400 v _ _ _ _ C). apply (ibmem_cslot v _ _ _ _ _ C HM); rewrite ?length_Z_to_le_bytes; lia. }
      rewrite (pull_null b H0 Hn'), (ib_in_fst_nil (b_i b) Hn').
      exists R4, (wbytes M3 (zw (bc_NF v + 32)) (Z_to_le_bytes 8 0)), pcb_leave.
      split; [exact (mstepsF_trans s6a_segs RNG _ _ _ MS1 (mstepsF_trans s6a_segs RNG _ _ _ MS2
                       (mstepsF_trans s6a_segs RNG _ _ _ MS3 MS4)))|].
      split.
      { apply (ib_mframe_trans v _ M3); [apply (ib_mframe_trans v _ M2); [mfr 2 | mfr 0] | mfr 1]. }
      split; [reflexivity|].
      split; [exists 0, p0; exact (ibmem_null v (bput b p0) I0 M3 Z_BUF_ERROR C HM3)|].
      split; [unfold IBFIX; keepr; repeat split; assumption|].
      cbn [set_ret null_in w_r wset_r wset_c irset_ret irset_have irset_next ir_have ir_left ir_ret].
      split; [unfold IBVARSL; cbn [set_ret null_in w_r wset_r wset_c irset_ret irset_have irset_next ir_have];
              split; [exact R4_24 | keepr; exact R3_17]|].
      split; [apply cell_write_other; [subst M3; apply cell_write_same; lia | ..]; rewrite ?length_Z_to_le_bytes; lia|].
      split; [exact R4_10 | exact R4_18].
    - (* in() served bs *)
      destruct served; [cbn in Hn; contradiction|].
      destruct bs as [|x bs']; [cbn in Hn; contradiction|].
      destruct (in_served_call v C RNG FP sto_IR (bput b p0) I0 R1 M (x :: bs') RET HM ltac:(keepr; exact F2) R1_10 R1_11 R1_1
                  Ebi ltac:(discriminate))
        as (R2 & MS2 & R2_10 & FR2).
      pose proof (bm_inp _ _ _ _ HM ltac:(change (b_i (bput b p0)) with (b_i b); rewrite Ebi; reflexivity)) as (Hlen & _).
      change (b_i (bput b p0)) with (b_i b) in Hlen. rewrite Ebi in Hlen. cbn [snd] in Hlen.
      assert (L1 : 1 <= zlength (x :: bs')) by (unfold zlength; cbn [length]; lia).
      assert (DCF : bc_CP v + 48 <= FA \/ bc_sp v <= bc_CP v).
      { assert (P : forall y, bc_CP v <= y < bc_CP v + 48 -> ~ (FA <= y < FA + (bc_sp v - FA))).
        { intros y Hy. pose proof (proj1 (proj2 (bx_d_sC v C y Hy))) as H. lia. }
        pose proof (ptw_iv (bc_CP v) 48 FA (bc_sp v - FA) ltac:(lia) ltac:(lia) P). lia. }
      assert (C472s : cell s6a_segs (wbytes (wbytes (wbytes M (zw (bc_CSP v - 8)) (Z_to_le_bytes 8 (bv_unsigned (zw sto_IR))))
                                          (zw (bc_CP v + 12)) (Z_to_le_bytes 4 1))
                                  (zw (bc_NF v + 32)) (Z_to_le_bytes 8 (bc_INP v)))
                        (FA + 472) 8 (bc_NF v + 32)).
      { apply cell_write_other; [apply cell_write_other; [apply cell_write_other; [| ..] | ..] | ..];
          [apply (ib_fslot v M); [exact Hfr | unfold ib_fslots; cbn [In]; repeat (first [left; reflexivity | right])] | ..];
          rewrite ?length_Z_to_le_bytes; unfold IB_CSTK in *; cbn [Z.of_nat Pos.of_succ_nat Pos.succ]; lia. }
      destruct (sto_ir_go RNG (wbytes (wbytes (wbytes M (zw (bc_CSP v - 8)) (Z_to_le_bytes 8 (bv_unsigned (zw sto_IR))))
                                          (zw (bc_CP v + 12)) (Z_to_le_bytes 4 1))
                                  (zw (bc_NF v + 32)) (Z_to_le_bytes 8 (bc_INP v)))
                  R2 FA (bc_NF v) (zlength (x :: bs')) ltac:(keepr; exact F9) R2_10
                  ltac:(lia) ltac:(lia) ltac:(lia) C472s (fp_frame472 v RNG FP C))
        as (R3 & MS3 & R3_24 & R3_17 & FR3).
      rewrite (pull_refill b (x :: bs') H0 Ebi ltac:(discriminate)).
      pose proof (ibmem_pull v (bput b p0) I0 M (x :: bs') (bv_unsigned (zw sto_IR)) C HM H0 Ebi ltac:(discriminate))
        as HM2.
      exists R3, (wbytes (wbytes (wbytes M (zw (bc_CSP v - 8)) (Z_to_le_bytes 8 (bv_unsigned (zw sto_IR))))
                                 (zw (bc_CP v + 12)) (Z_to_le_bytes 4 1))
                         (zw (bc_NF v + 32)) (Z_to_le_bytes 8 (bc_INP v))), sto_O.
      split; [exact (mstepsF_trans s6a_segs RNG _ _ _ MS1 (mstepsF_trans s6a_segs RNG _ _ _ MS2 MS3))|].
      split.
      { apply (ib_mframe_trans v _ (wbytes (wbytes M (zw (bc_CSP v - 8)) (Z_to_le_bytes 8 (bv_unsigned (zw sto_IR))))
                                            (zw (bc_CP v + 12)) (Z_to_le_bytes 4 1)));
          [apply (ib_mframe_trans v _ (wbytes M (zw (bc_CSP v - 8)) (Z_to_le_bytes 8 (bv_unsigned (zw sto_IR)))));
           [mfr 2 | mfr 5] | mfr 1]. }
      assert (Hhv : ir_have (w_r (refill (b_w b) (x :: bs'))) = zlength (x :: bs'))
        by (rewrite refill_have by lia; rewrite H0; lia).
      split; [reflexivity|]. split; [exists (bc_INP v); exact HM2|].
      split; [unfold IBFIXL; keepr; exact HF|].
      cbn [b_w].
      split.
      { unfold STOREGS. cbn [b_w]. rewrite Hhv.
        split; [keepr; exact G19|]. split; [exact R3_24|]. split; [keepr; exact G21|]. split; [keepr; exact G20|].
        split; [keepr; exact G18 | exact R3_17]. }
      split; [apply cell_write_other; [apply cell_write_other; [apply cell_write_other; [exact Clen | ..] | ..] | ..];
              rewrite ?length_Z_to_le_bytes; lia|].
      split; [rewrite Hhv; lia|].
      right. exists (x :: bs'). split; [reflexivity|]. split; [discriminate|]. split; [exact H0 | reflexivity].
  Qed.
End Pull.
End FXG.
