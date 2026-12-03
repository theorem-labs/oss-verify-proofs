



(* ZIB_A, arm group TABLE (       ,           ): the ASan twin of                 TABLE's zero fill over the walk's
   relation, on IbA_Tab5a's walks: from the order loop's exit (olx at tab_X, +0xa88) to the CODES table's call site
   (ttr at tab_C, +0xb54), against lenlens_while2. The C keeps the old have at state + 140 while it fills and stores 19
   at the end (+0xb3c); the model counts have up to 19. ASan's fill head (+0xacc) has a0 = s9 = &order[j], a1 = j + 1,
   s3 = &nlen.
   zlib 1.4 (                       ): the exit is +0xa14, the fill head +0xa58, the call site +0xae0; s8 = &codes
   (from frame 80) through the fill; put lives in frame 296 (IbA_Tab8a's IBVARS3); s3 = have's shadow address. *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState Inftrees InflateFast InflateArms InfBack.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require DAUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowE1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowSym.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S Require Import InflMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require ZArmsGen.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbLib6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbMem6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbPull6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbIn6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_Tab0a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_TabMa. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_TabM2a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_TabM3a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_Tab1a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_Tab2a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_Tab3a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_Tab4a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_Tab5a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_Tab8a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_Tab9a.
Import ListNotations.
Local Open Scope Z_scope.
#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac sp_has_dn P := lazymatch P with | _ \/ _ => idtac | ~ _ => idtac | ?A /\ ?B => first [ sp_has_dn A | sp_has_dn B ] end.
Local Ltac sp_dhide := repeat match goal with H : ?P |- _ => sp_has_dn P; change (id P) in H end.
Local Ltac sp_dshow := repeat match goal with H : id ?P |- _ => change P in H end.
Local Ltac sp_dstg tac := first [ solve [ tac ] | match goal with H : id ?P |- _ => change P in H; solve [ tac ] end
                                | solve [ sp_dshow; tac ] ].
Local Ltac sp_lia := sp_dhide; sp_dstg ltac:(lia).
Local Ltac sp_mf :=
  split; [intros ? ?; repeat apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.StoreOk.wbytes_grows; assumption|];
  intros ? ? ? ? ? ? ? ? ?; rewrite !OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.wbytes_inside; rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.length_Z_to_le_bytes;
  first [reflexivity | (cbn [Z.of_nat Pos.of_succ_nat Pos.succ]; sp_lia)].

(* the frame of one more store on a memory named by a set variable *)
Ltac tb_mf1 :=
  split; [intros ? ?; apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.StoreOk.wbytes_grows; assumption|];
  intros ? ? ? ? ? ? ? ? ?; rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.wbytes_inside; rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.length_Z_to_le_bytes; first [reflexivity | tb_zl].

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

Section Fill.
  Variable v : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.ibcv.
  Hypothesis C : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.ibctx v.
  Variable RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint.
  Hypothesis FP : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbFp6a.IBFP v RNG.
  Local Abbreviation FA := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.fa_of (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.bc_sp v)).
  Local Abbreviation S := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.bc_S v).

  (* BOTH (b3): what every point after the order loop keeps: t1 = x6 and s11 = x27 = have's shadow address (the
     fill's end reads t1, the CODES return reads s11), s3 = x19 = (S + 120) >> 3 (the call's setup reads it), left
     in frame 376, put in frame 328, the walk's ranges *)
  Definition tkeep (w : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iw) (R : bvmap 5 word) (M : word -> option byte) : Prop :=
    let r := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r w in
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 6 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ((S + 156) / 2 ^ 3 + 2147450880)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 27 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ((S + 156) / 2 ^ 3 + 2147450880) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 19 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (Z.shiftr (S + 120) 3)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (FA + 376) 8 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_left r) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_Tab9a.tfr v M /\ 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_left r < 2 ^ 63
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (FA + 328) 8 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.bc_W v + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_put r)
    /\ 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_bits r < 64 /\ 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_hold r < 2 ^ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_bits r
    /\ (forall j, 0 <= j < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_have r -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ic_input (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_c w)) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_next r + j) < 256).

  (** the fill loop's head (tab_F, at have = j); state + 156 still holds the order loop's count nc. BOTH (b3): a0 =
      a7 = &order[j], a2 = j + 1, a4 = &lenbits, a3 = 2 * j, t0 = 38, s2 = order[]'s base *)
  Definition zfr (bx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.ibst) (I0 : Z) (R : bvmap 5 word) (M : word -> option byte) (nc : Z) : Prop :=
    let s := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_s (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w bx) in
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.IBMEM v bx I0 M /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.IBFIX v R /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_Tab8a.IBVARS3 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w bx) R /\ tkeep (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w bx) R M
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.IB_ORDER + 2 * OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_have s) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 17 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.IB_ORDER + 2 * OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_have s)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 12 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_have s + 1) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 14 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 136)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 13 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (2 * OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_have s) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 5 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw 38 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 18 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.IB_ORDER
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (S + 144) 4 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_ncode s) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (S + 148) 4 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_nlen s)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (S + 152) 4 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_ndist s) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (S + 156) 4 nc
    /\ 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_have s < 19 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_TabM3a.lens7 s /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_len (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_lens s) = 320.

  (** the CODES call site (tab_C): have = 19 everywhere, a4 = &lenbits (BOTH; ASan: s8 = &codes) *)
  Definition ttr (bx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.ibst) (I0 : Z) (R : bvmap 5 word) (M : word -> option byte) : Prop :=
    let s := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_s (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w bx) in
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.IBMEM v bx I0 M /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.IBFIX v R /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_Tab8a.IBVARS3 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w bx) R /\ tkeep (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w bx) R M /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_Tab9a.tcells v s M /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_have s = 19
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_TabM3a.lens7 s /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 14 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 136).

  (** one fill trip's store over the relation *)
  Lemma zf_mem : forall (bx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.ibst) (I0 : Z) (M : word -> option byte) (w : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iw),
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.IBMEM v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.bset_w bx w) I0 M -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_have (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_s w) < 19 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.IBMEM v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.bset_w bx (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_TabMa.ll2_w w)) I0
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes M (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 168 + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.order_a (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_have (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_s w)) * 2 ^ 1)) (Z_to_le_bytes 2 0)).
  Proof using C.
    intros bx I0 M w HM Hh.
    pose proof (bx_S v C) as (CS1 & CS2 & CS3).
    pose proof (ib_order_range _ Hh) as Ho.
    pose proof (ibmem_sf v _ _ _ HM) as SF. rewrite b_w_bset in SF.
    pose proof (sf_lens v C (w_s w) M (arr_get order_a (is_have (w_s w))) 0 SF ltac:(lia) ltac:(lia)) as SF2.
    replace (zw (S + 168 + arr_get order_a (is_have (w_s w)) * 2 ^ 1))
      with (zw (S + 168 + 2 * arr_get order_a (is_have (w_s w)))) by (f_equal; lia).
    assert (SF3 : ib_sfields v (w_s (ll2_w w))
                    (wbytes M (zw (S + 168 + 2 * arr_get order_a (is_have (w_s w)))) (Z_to_le_bytes 2 0)))
      by (unfold ll2_w; cbn [w_s]; change (wrap16 0) with 0; exact SF2).
    pose proof (ibmem_sw1 v C (bset_w bx w) (ll2_w w) I0 M (S + 168 + 2 * arr_get order_a (is_have (w_s w)))
                  (Z_to_le_bytes 2 0) HM ltac:(lia) ltac:(tb_len) SF3 eq_refl eq_refl eq_refl eq_refl) as H.
    rewrite bset_w_twice in H. exact H.
  Qed.

  (** the fill loop: from have = 19 - n to 19 *)
  Lemma tab_zloop : forall (n : nat) (bx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.ibst) (I0 : Z) (R : bvmap 5 word) (M : word -> option byte) (nc : Z) (k : nat),
    zfr bx I0 R M nc -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_have (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_s (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w bx)) = 19 - Z.of_nat n -> (1 <= n)%nat -> (n <= k)%nat ->
    match OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateArms.lenlens_while2 k (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w bx) with
    | OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ARun _ w1 => exists R1 M1, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_Tab5a.tab_F) M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_Tab5a.tab_C) M1 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
        /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.ib_mframe v M M1 /\ ttr (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.bset_w bx w1) I0 R1 M1
    | _ => False
    end.
  Proof using C FP.
    fp_ctx v C RNG FP.
    induction n as [|n IH]; intros bx I0 R M nc k HZ Hh Hn Hk; [lia|].
    pose proof HZ as (HM & HF & HV & HK & G10 & G25 & G11 & G19 & G13 & G5 & G18 & T128 & T132 & T136 & T140 & Hhh & HL7 & HLl).
    pose proof HK as (K22 & K27 & K19 & KL & KT & Klf & KP & Kb & Kh & Kin).
    pose proof (bx_sp v C) as (Csp1 & Csp2 & Csp3 & Csp4). pose proof (bx_S v C) as (CS1 & CS2 & CS3).
    pose proof (bx_am v C) as (Am_C & Am_F & Am_N & Am_Z & Am_S & _).
    pose proof (fa_of_bounds (bc_sp v)) as (Fa1 & Fa2). pose proof (bx_o_S v C) as OS. unfold IB_SAVE in *.
    assert (S47 : S + 7176 <= 2 ^ 47) by (clear - Am_S; unfold amem_rng, SHB, HIGHMEM_LO in Am_S; lia).
    assert (DS : S + 7176 <= FA \/ FA + 504 <= S).
    { assert (P : forall x, S <= x < S + 7176 -> ~ (FA <= x < FA + (bc_sp v - FA))).
      { intros x Hx. pose proof (proj1 (proj2 (bx_d_sS v C x Hx))) as H. lia. }
      pose proof (ptw_iv S 7176 FA (bc_sp v - FA) ltac:(lia) ltac:(lia) P). lia. }
    pose proof HF as (F2 & F8 & F9 & F23 & F3 & F4). pose proof HV as (V25 & V21 & V24).
    pose proof (bm_fr _ _ _ _ HM) as Hfr.
    pose proof (bm_sh _ _ _ _ HM) as (_ & _ & ZS & _ & _ & _ & _ & _ & _ & _ & ZO & _).
    pose proof (bm_rod _ _ _ _ HM) as RC.
    assert (C432 : cell s6a_segs M (FA + 432) 8 (S + 168)) by tb_fs.
    (* BOTH (b3): frame 424 = lnot (S + 168): ib_fslots' row, as the cell's unsigned value *)
    assert (C424 : cell s6a_segs M (FA + 424) 8 (2 ^ 64 - (S + 168) - 1)).
    { assert (C424r : cell s6a_segs M (FA + 424) 8 (- (S + 168) - 1)) by tb_fs.
      replace (2 ^ 64 - (S + 168) - 1) with ((- (S + 168) - 1) mod 2 ^ 64)
        by (rewrite <- (Z.mod_add (- (S + 168) - 1) 1 (2 ^ 64)) by lia; rewrite Z.mod_small by lia; lia).
      unfold cell in C424r |- *. rewrite Z_to_le_bytes_mod64 by lia. exact C424r. }
    assert (WL : forall x : word, S + 168 <= bv_unsigned x < S + 206 -> M x <> None)
      by (intros y Hy; apply (bm_map_S _ _ _ _ HM); lia).
    assert (HMw : IBMEM v (bset_w bx (b_w bx)) I0 M) by (rewrite bset_w_self; exact HM).
    set (w := b_w bx) in *. set (j := is_have (w_s w)) in *.
    pose proof (ib_order_range j ltac:(lia)) as Ho.
    destruct k as [|k]; [lia|].
    rewrite (ll2_trip0 k w ltac:(apply Z.ltb_lt; lia)).
    pose proof (zf_mem bx I0 M w HMw ltac:(lia)) as HM1.
    destruct (order_shadow_at M j ZO ltac:(lia)) as (kk & Hkk & Hok & Rk).
    assert (Hj1 : is_have (w_s (ll2_w w)) = j + 1) by (unfold ll2_w; cbn [w_s is_have iset_have]; apply wrap32_id; lia).
    destruct (lens7_ll2 w HLl ltac:(lia) HL7) as (HL7' & HLl').
    set (Mz := wbytes M (zw (S + 168 + arr_get order_a j * 2 ^ 1)) (Z_to_le_bytes 2 0)) in *.
    assert (HMz : IBMEM v (bset_w bx (ll2_w w)) I0 Mz) by exact HM1.
    assert (MFz : ib_mframe v M Mz) by (subst Mz; first [ solve [ sp_mf ] | tb_mf ]).
    assert (Cz : forall a x, S + 144 <= a -> a + 4 <= S + 160 -> cell s6a_segs M a 4 x -> cell s6a_segs Mz a 4 x)
      by (intros a x H1 H2 Cx; subst Mz; apply cell_write_other; [exact Cx | ..]; tb_len).
    assert (HK1 : forall R1 : bvmap 5 word, getr R1 6 = getr R 6 -> getr R1 27 = getr R 27 ->
                    getr R1 19 = getr R 19 -> tkeep (ll2_w w) R1 Mz).
    { intros R1 E22 E27 E19. unfold tkeep. cbv zeta. cbn [ll2_w w_r w_c].
      split; [rewrite E22; exact K22|]. split; [rewrite E27; exact K27|]. split; [rewrite E19; exact K19|].
      split; [subst Mz; apply cell_write_other; [exact KL | ..]; tb_len|]. split; [subst Mz; apply (tfr_w v C); [exact KT | tb_len ..]|].
      split; [exact Klf|]. split; [subst Mz; apply cell_write_other; [exact KP | ..]; tb_len|].
      split; [exact Kb|]. split; [exact Kh | exact Kin]. }
    destruct (Z_lt_le_dec (j + 1) 19) as [Lt|Ge].
    - (* back to the head *)
      destruct (tab_f_trip M R FA S j F9 G10 G25 G13 G11 G5 G18 F23 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ZS RC C432 C424 WL RNG FpF FpS FpSs FpO FpOs
                  kk Hkk Hok Rk Lt) as (R1 & MS & R1_10 & R1_25 & R1_13 & R1_11 & FR1).
      assert (HZ1 : zfr (bset_w bx (ll2_w w)) I0 R1 Mz nc).
      { unfold zfr. rewrite b_w_bset, Hj1.
        split; [exact HM1|]. split; [unfold IBFIX; rewrite !FR1 by reflexivity; exact HF|].
        split; [unfold IBVARS3; cbn [ll2_w w_r]; rewrite !FR1 by reflexivity; exact HV|].
        split; [apply HK1; apply FR1; reflexivity|].
        split; [exact R1_10|]. split; [exact R1_25|]. split; [exact R1_11|].
        split; [rewrite FR1 by reflexivity; exact G19|].
        split; [exact R1_13|]. split; [rewrite FR1 by reflexivity; exact G5|].
        split; [rewrite FR1 by reflexivity; exact G18|].
        split; [apply Cz; [lia | lia | exact T128]|]. split; [apply Cz; [lia | lia | exact T132]|].
        split; [apply Cz; [lia | lia | exact T136]|]. split; [apply Cz; [lia | lia | exact T140]|].
        split; [lia|]. split; [exact HL7' | exact HLl']. }
      specialize (IH (bset_w bx (ll2_w w)) I0 R1 Mz nc k HZ1 ltac:(rewrite b_w_bset, Hj1; lia) ltac:(lia) ltac:(lia)).
      rewrite b_w_bset in IH.
      destruct (lenlens_while2 k (ll2_w w)) as [[] w2 | w2 | rc w2]; [| exact IH | exact IH].
      destruct IH as (R2 & M2 & MS2 & MF2 & HT2). exists R2, M2.
      split; [exact (mstepsF_trans s6a_segs RNG _ _ _ MS MS2)|].
      split; [eapply (ib_mframe_trans v); [exact MFz | exact MF2]|]. rewrite bset_w_twice in HT2. exact HT2.
    - (* the last slot: have = 19 stored, on to the call *)
      assert (E19 : j + 1 = 19) by lia.
      destruct (tab_f_last M R FA S j F9 G10 G25 G13 G11 G5 G18 F23 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ZS RC C432 C424 WL RNG FpF FpS FpSs FpO FpOs
                  kk Hkk Hok Rk E19) as (R1 & MS & FR1).
      pose proof (bm_sh _ _ _ _ HMz) as (_ & _ & ZS1 & _).
      pose proof (bm_fr _ _ _ _ HMz) as Hfr1.
      assert (C384 : cell s6a_segs Mz (FA + 416) 8 (S + 156)) by tb_fs.
      assert (WS : forall x : word, S + 156 <= bv_unsigned x < S + 160 -> Mz x <> None)
        by (intros y Hy; apply (bm_map_S _ _ _ _ HMz); lia).
      destruct (tab_fe RNG Mz R1 FA S ltac:(rewrite FR1 by reflexivity; exact F9) ltac:(rewrite FR1 by reflexivity; exact K22)
                  ltac:(lia) ltac:(lia) CS3 DS ZS1 C384 WS FpF FpS FpSs)
        as (R2 & MS2 & FR2).
      assert (Ex : lenlens_while2 k (ll2_w w) = ARun tt (ll2_w w)).
      { destruct k as [|k]; [reflexivity|]. apply ll2_exit0. apply Z.ltb_ge. lia. }
      rewrite Ex. exists R2, (wbytes Mz (zw (S + 156)) (Z_to_le_bytes 4 19)).
      split; [exact (mstepsF_trans s6a_segs RNG _ _ _ MS MS2)|].
      split; [eapply (ib_mframe_trans v); [exact MFz | tb_mf1]|].
      unfold ttr. rewrite b_w_bset.
      split; [apply (ibmem_sfree_a v C); [exact HMz | lia | tb_len]|].
      split; [unfold IBFIX; rewrite !FR2, !FR1 by reflexivity; exact HF|].
      split; [unfold IBVARS3; cbn [ll2_w w_r]; rewrite !FR2, !FR1 by reflexivity; exact HV|].
      split.
      { pose proof (HK1 R1 ltac:(apply FR1; reflexivity) ltac:(apply FR1; reflexivity) ltac:(apply FR1; reflexivity))
          as (L22 & L27 & L19 & LL & LT & Llf & LP & Lr).
        unfold tkeep. cbv zeta. rewrite !FR2 by reflexivity.
        split; [exact L22|]. split; [exact L27|]. split; [exact L19|].
        split; [apply cell_write_other; [exact LL | ..]; tb_len|]. split; [apply (tfr_w v C); [exact LT | tb_len ..]|].
        split; [exact Llf|]. split; [apply cell_write_other; [exact LP | ..]; tb_len | exact Lr]. }
      split.
      { unfold tcells. cbn [ll2_w w_s is_ncode is_nlen is_ndist is_have iset_have iset_lens]. rewrite wrap32_id by lia.
        fold j. replace (j + 1) with 19 by lia.
        split; [apply cell_write_other; [apply Cz; [lia | lia | exact T128] | ..]; tb_len|].
        split; [apply cell_write_other; [apply Cz; [lia | lia | exact T132] | ..]; tb_len|].
        split; [apply cell_write_other; [apply Cz; [lia | lia | exact T136] | ..]; tb_len|].
        apply cell_write_same; lia. }
      split; [rewrite Hj1; lia|]. split; [exact HL7'|].
      rewrite FR2, FR1 by reflexivity; exact G19.
  Qed.

  (** from the order loop's exit to the call site *)
  Lemma tab_fill : forall (bx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.ibst) (I0 : Z) (R : bvmap 5 word) (M : word -> option byte),
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_Tab9a.olx v bx I0 R M -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_TabM3a.lens7 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_s (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w bx)) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_len (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_lens (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_s (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w bx))) = 320 ->
    match OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateArms.lenlens_while2 19 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w bx) with
    | OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ARun _ w1 => exists R1 M1, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_Tab3a.tab_X) M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_Tab5a.tab_C) M1 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
        /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.ib_mframe v M M1 /\ ttr (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.bset_w bx w1) I0 R1 M1
    | _ => False
    end.
  Proof using C FP.
    fp_ctx v C RNG FP.
    intros bx I0 R M (HM & HF & HV & HT & CL & TF & Hlf & CP & Eh & Hnc & G11 & G25 & G22 & G20 & GS11 & Hb & Hho & Hin) HL7 HLl.
    pose proof (bx_sp v C) as (Csp1 & Csp2 & Csp3 & Csp4). pose proof (bx_S v C) as (CS1 & CS2 & CS3).
    pose proof (bx_am v C) as (Am_C & Am_F & Am_N & Am_Z & Am_S & _).
    pose proof (fa_of_bounds (bc_sp v)) as (Fa1 & Fa2). unfold IB_SAVE in *.
    assert (S47 : S + 7176 <= 2 ^ 47) by (clear - Am_S; unfold amem_rng, SHB, HIGHMEM_LO in Am_S; lia).
    pose proof HF as (F2 & F8 & F9 & F23 & F3 & F4).
    pose proof (bm_fr _ _ _ _ HM) as Hfr.
    assert (C80 : cell s6a_segs M (FA + 440) 8 (S + 136)) by tb_fs.
    assert (HK : tkeep (b_w bx) R M).
    { unfold tkeep. split; [exact G22|]. split; [exact GS11|]. split; [exact G20|].
      split; [exact CL|]. split; [exact TF|]. split; [exact Hlf|]. split; [exact CP|].
      split; [exact Hb|]. split; [exact Hho | exact Hin]. }
    destruct (Z.eq_dec (is_ncode (w_s (b_w bx))) 19) as [N19|N18].
    - (* have = 19 already *)
      rewrite Eh, N19 in G11.
      destruct (tab_x_skip RNG M R FA S F9 G11 ltac:(lia) ltac:(lia) C80 FpF FpS FpSs) as (R1 & MS & R1_24 & FR1).
      rewrite (ll2_exit0 18 (b_w bx) ltac:(apply Z.ltb_ge; lia)).
      exists R1, M. split; [exact MS|]. split; [apply ib_mframe_refl|].
      unfold ttr. rewrite b_w_bset, bset_w_self.
      split; [exact HM|]. split; [unfold IBFIX; rewrite !FR1 by reflexivity; exact HF|].
      split; [unfold IBVARS3; rewrite !FR1 by reflexivity; exact HV|].
      split; [unfold tkeep; cbv zeta; rewrite !FR1 by reflexivity; exact HK|].
      split; [exact HT|]. split; [lia|]. split; [exact HL7|].
      exact R1_24.
    - (* the fill from have = ncode *)
      pose proof HT as (T128 & T132 & T136 & T140).
      destruct (tab_x_fill RNG M R FA S (is_ncode (w_s (b_w bx))) F9 ltac:(rewrite <- Eh; exact G11) G25 ltac:(lia)
                  ltac:(lia) ltac:(lia) C80 FpF FpS FpSs)
        as (R1 & MS & R1_10 & R1_25 & R1_13 & R1_11 & R1_19 & R1_5 & FR1).
      assert (HZ : zfr (bset_w bx (b_w bx)) I0 R1 M (is_ncode (w_s (b_w bx)))).
      { unfold zfr. rewrite b_w_bset, bset_w_self, Eh.
        split; [exact HM|]. split; [unfold IBFIX; rewrite !FR1 by reflexivity; exact HF|].
        split; [unfold IBVARS3; rewrite !FR1 by reflexivity; exact HV|].
        split; [unfold tkeep; cbv zeta; rewrite !FR1 by reflexivity; exact HK|].
        split; [exact R1_10|]. split; [exact R1_25|]. split; [exact R1_11|]. split; [exact R1_19|].
        split; [exact R1_13|]. split; [exact R1_5|]. split; [rewrite FR1 by reflexivity; exact G25|].
        split; [exact T128|]. split; [exact T132|]. split; [exact T136|]. split; [rewrite Eh in T140; exact T140|].
        split; [lia|]. split; [exact HL7 | exact HLl]. }
      pose proof (tab_zloop (Z.to_nat (19 - is_ncode (w_s (b_w bx)))) (bset_w bx (b_w bx)) I0 R1 M
                    (is_ncode (w_s (b_w bx))) 19 HZ ltac:(rewrite b_w_bset; lia) ltac:(lia) ltac:(lia)) as ZL.
      rewrite b_w_bset in ZL.
      destruct (lenlens_while2 19 (b_w bx)) as [[] w1 | w1 | rc w1]; [| exact ZL | exact ZL].
      destruct ZL as (R2 & M2 & MS2 & MF2 & HT2). exists R2, M2.
      split; [exact (mstepsF_trans s6a_segs RNG _ _ _ MS MS2)|]. split; [exact MF2|].
      rewrite bset_w_twice in HT2. exact HT2.
  Qed.
End Fill.
End FXG.
