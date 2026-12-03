(*            (shared C5               , rules                ):                                ,                 11-15 text                             (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* DRAFT of the both twin (b3, seat of             ): NOT BUILT, NOT REVIEWED. Made by                   from the ASan template                   (md5         ) with the patch list                             (1 patches). the counts over the walk's relation, composed over the both walks of IbA_Tab2a: t14_mem is the both store order (FA + 88, nlen, FA + 56, ndist, ncode); tab_t14 takes x17, x28, x19 = (S + 120) >> 3, left's cell 376, the spills in frames 176 / 112 and put's cell 328; the BAD branch has no store of left (left's cell is carried); the in-range branch gives the both olr. t14_mem and tab_t14 are RE-STATED. The header's words are the template's and STALE. *)
(* ZIB_A, arm group TABLE (       ,           ): the ASan twin of                 up to the order loop: the counts
   after NEEDBITS(14) over the walk's relation, on IbA_Tab2a's walks (+0x554). In range (tab_chk_ok): the four counter
   stores, have = 0, to the order loop's head with olr. Out of range (tab_chk_bad): the msg, mode = BAD, to the
   dispatch with IBHEAD. The stores go through IbA_TabFa.ibmem_ftmp (frame 72 / 80), IbA_Tab9a.ibmem_sfree_a (the
   counters) and IbMem6a.ibmem_sstore (msg and mode). *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbLib6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbMem6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbPull6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbIn6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_Tab0a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_TabMa. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_TabM2a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_TabM3a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_Tab10a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_Tab1a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_Tab2a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_Tab3a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_Tab4a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_Tab8a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_Tab9a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_TabFa.
Import ListNotations.
Local Open Scope Z_scope.
#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Strategy opaque [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Inftrees.inflate_table].

(* the frame of n more stores on a memory named by a set variable *)
Ltac tb_mf1 :=
  split; [intros ? ?; apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.StoreOk.wbytes_grows; assumption|];
  intros ? ? ? ? ? ? ? ? ?; rewrite !OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.wbytes_inside; rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.length_Z_to_le_bytes; first [reflexivity | tb_zl].
Ltac tb_mf2 :=
  split; [intros ? ?; do 2 apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.StoreOk.wbytes_grows; assumption|];
  intros ? ? ? ? ? ? ? ? ?; rewrite !OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.wbytes_inside; rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.length_Z_to_le_bytes; first [reflexivity | tb_zl].
Ltac tb_mf3 :=
  split; [intros ? ?; do 3 apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.StoreOk.wbytes_grows; assumption|];
  intros ? ? ? ? ? ? ? ? ?; rewrite !OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.wbytes_inside; rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.length_Z_to_le_bytes; first [reflexivity | tb_zl].
(*                          tb_mf / tb_mf2 / tb_mf3 cost 80 s / 153 s / 317 s here (an Ltac profile of tab_t14: one
   lia over nine negated ranges). One store at a time through IbA_Sto6a.ib_mframe_w instead, the store's range k as in
   IbA_Cl9a.clA_mfr: 0 the frame, 3 the state block, 4 ZP's block *)
Ltac tb_pick k :=
  lazymatch k with
  | 0 => left | 1 => right; left | 2 => right; right; left | 3 => do 3 right; left | 4 => do 4 right; left
  | 5 => do 5 right; left | 6 => do 6 right; left | 7 => do 7 right
  end.
Ltac tb_mfw k :=
  apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_Sto6a.ib_mframe_w; rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ];
  [lia | lia | let y := fresh "y" in let Hy := fresh "Hy" in intros y Hy; tb_pick k; lia].
(* peel the outermost store of the right-hand memory *)
Ltac tb_mfo k :=
  lazymatch goal with
  | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.ib_mframe ?v ?M (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes ?M' ?a ?bs) => apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbLib6a.ib_mframe_trans v M M' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes M' a bs)); [| tb_mfw k]
  end.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

Section T14.
  Variable v : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.ibcv.
  Hypothesis C : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.ibctx v.
  Variable RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint.
  Hypothesis FP : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbFp6a.IBFP v RNG.
  Local Abbreviation FA := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.fa_of (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.bc_sp v)).
  Local Abbreviation S := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.bc_S v).
  Local Abbreviation ZP := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.bc_ZP v).

  (** a new walk state with the same state block facts, input and put, on the same memory *)
  Lemma ibmem_ws : forall (b : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.ibst) (w' : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iw) (I0 : Z) (M : word -> option byte),
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.IBMEM v b I0 M -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbMem6a.ib_sfields v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_s w') M ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_put (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r w') = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_put (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b)) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_next (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r w') = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_next (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b)) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_have (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r w') = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_have (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b)) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ic_input (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_c w') = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ic_input (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_c (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b)) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.IBMEM v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.bset_w b w') I0 M.
  Proof using C.
    intros b w' I0 M HM SF Ep En Eh Ei.
    apply (ibmem_sstore v b w' I0 M M C HM (fun x Hx => Hx) (fun x _ _ => eq_refl) SF); [| exact Ep | exact En
                                                                                       | exact Eh | exact Ei].
    destruct (bm_zs _ _ _ _ HM) as (Cm & _). exact Cm.
  Qed.

  (** the stores of the counts' decode, their frame temporaries, and the model's counts *)
  (* BOTH (b3, IbA_Tab2a): the counts store nlen's shadow address to frame 88, nlen, ndist's shadow address to
     frame 56, ndist, ncode *)
  Lemma t14_mem : forall (bx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.ibst) (I0 : Z) (M : word -> option byte) (y1 y2 x1 x2 x3 : Z),
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.IBMEM v bx I0 M ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.IBMEM v bx I0
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes M (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (FA + 88)) (Z_to_le_bytes 8 y1)) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 148)) (Z_to_le_bytes 4 x1))
                              (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (FA + 56)) (Z_to_le_bytes 8 y2))
                      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 152)) (Z_to_le_bytes 4 x2))
              (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 144)) (Z_to_le_bytes 4 x3)).
  Proof using C.
    intros bx I0 M y1 y2 x1 x2 x3 HM.
    pose proof (ibmem_ftmp v C bx I0 _ 88 (Z_to_le_bytes 8 y1) HM ltac:(lia) ltac:(tb_len) ltac:(left; tb_len)
                  ltac:(tb_nfs)) as H0.
    pose proof (ibmem_sfree_a v C bx I0 _ (S + 148) (Z_to_le_bytes 4 x1) H0 ltac:(lia) ltac:(tb_len)) as H1.
    pose proof (ibmem_ftmp v C bx I0 _ 56 (Z_to_le_bytes 8 y2) H1 ltac:(lia) ltac:(tb_len) ltac:(left; tb_len)
                  ltac:(tb_nfs)) as H2.
    pose proof (ibmem_sfree_a v C bx I0 _ (S + 152) (Z_to_le_bytes 4 x2) H2 ltac:(lia) ltac:(tb_len)) as H3.
    exact (ibmem_sfree_a v C bx I0 _ (S + 144) (Z_to_le_bytes 4 x3) H3 ltac:(lia) ltac:(tb_len)).
  Qed.

  (** NEEDBITS(14) done: the counts, then the order loop's head or BAD. BOTH (b3): the address of next (x17), t3 = 2
      (x28) and the arm's s3 = (S + 120) >> 3 (x19) come in; the arm's two spills are in frames 176 / 112 *)
  Lemma tab_t14 : forall (bx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.ibst) (I0 : Z) (R : bvmap 5 word) (M : word -> option byte),
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.IBMEM v bx I0 M -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.IBFIX v R -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_Tab8a.IBVARS3 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w bx) R ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 17 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.bc_NF v + 32) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 28 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw 2 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 19 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (Z.shiftr (S + 120) 3) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (FA + 376) 8 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_left (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w bx))) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (FA + 176) 8 (Z.shiftr (S + 108) 3) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (FA + 112) 8 (Z.shiftr (S + 136) 3) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (FA + 328) 8 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.bc_W v + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_put (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w bx))) ->
    0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_left (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w bx)) < 2 ^ 63 ->
    14 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_bits (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w bx)) < 64 -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_hold (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w bx)) < 2 ^ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_bits (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w bx)) ->
    (forall j, 0 <= j < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_have (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w bx)) ->
          0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ic_input (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_c (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w bx))) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_next (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w bx)) + j) < 256) ->
    ((286 <? OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_nlen (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_s (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_TabMa.tab_hw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w bx)))) || (30 <? OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_ndist (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_s (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_TabMa.tab_hw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w bx)))) = true ->
       exists R1 M1, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_Tab1a.tab_E) M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.pcb_disp) M1 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
         /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.ib_mframe v M M1 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.IBMEM v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.bset_w bx (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_TabMa.tab_badw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_TabMa.tab_hw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w bx)))) I0 M1
         /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.IBHEAD v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_TabMa.tab_badw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_TabMa.tab_hw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w bx))) R1 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.IBVARS v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_TabMa.tab_badw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_TabMa.tab_hw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w bx))) R1
         /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M1 (FA + 376) 8 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_left (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_TabMa.tab_badw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_TabMa.tab_hw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w bx))))))
    /\ (((286 <? OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_nlen (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_s (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_TabMa.tab_hw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w bx)))) || (30 <? OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_ndist (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_s (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_TabMa.tab_hw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w bx))))) = false ->
       exists R1 M1, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_Tab1a.tab_E) M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_Tab2a.tab_O) M1 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
         /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.ib_mframe v M M1 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_Tab9a.olr v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.bset_w bx (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_TabMa.tab_h0 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_TabMa.tab_hw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w bx)))) I0 R1 M1).
  Proof using C FP.
    fp_ctx v C RNG FP.
    intros bx I0 R M HM HF HV G17 G28 G19 CL C176 C112 CP Hlf Hb Hh Hin.
    pose proof (bx_sp v C) as (Csp1 & Csp2 & Csp3 & Csp4). pose proof (bx_S v C) as (CS1 & CS2 & CS3).
    pose proof (bx_ZP v C) as (CZ1 & CZ2 & CZ3). pose proof (bx_W v C) as (CW1 & CW2 & CW3).
    pose proof (bx_am v C) as (Am_C & Am_F & Am_N & Am_Z & Am_S & _).
    pose proof (fa_of_bounds (bc_sp v)) as (Fa1 & Fa2). unfold IB_SAVE in *.
    pose proof (bx_d_SW v C) as DSW. pose proof (bx_d_ZS v C) as DZS. pose proof (bx_d_ZW v C) as DZW.
    assert (S47 : S + 7176 <= 2 ^ 47) by (clear - Am_S; unfold amem_rng, SHB, HIGHMEM_LO in Am_S; lia).
    assert (Z47 : ZP + 112 <= 2 ^ 47) by (clear - Am_Z; unfold amem_rng, SHB, HIGHMEM_LO in Am_Z; lia).
    assert (DS : S + 7176 <= FA \/ FA + 504 <= S).
    { assert (P : forall x, S <= x < S + 7176 -> ~ (FA <= x < FA + (bc_sp v - FA))).
      { intros x Hx. pose proof (proj1 (proj2 (bx_d_sS v C x Hx))) as H. lia. }
      pose proof (ptw_iv S 7176 FA (bc_sp v - FA) ltac:(lia) ltac:(lia) P). lia. }
    assert (DZF : ZP + 112 <= FA \/ FA + (bc_sp v - FA) <= ZP).
    { assert (P : forall x, ZP <= x < ZP + 112 -> ~ (FA <= x < FA + (bc_sp v - FA))).
      { intros x Hx. pose proof (proj1 (proj2 (bx_d_sZ v C x Hx))) as H. lia. }
      exact (ptw_iv ZP 112 FA (bc_sp v - FA) ltac:(lia) ltac:(lia) P). }
    pose proof HF as (F2 & F8 & F9 & F23 & F3 & F4). pose proof HV as (V25 & V21 & V24).
    pose proof (bm_fr _ _ _ _ HM) as Hfr.
    pose proof (bm_sh _ _ _ _ HM) as (_ & _ & ZS & ZZ & _).
    assert (C232 : cell s6a_segs M (FA + 232) 8 (S + 148)) by tb_fs.
    assert (C192 : cell s6a_segs M (FA + 192) 8 (S + 152)) by tb_fs.
    assert (C416 : cell s6a_segs M (FA + 416) 8 (S + 156)) by tb_fs.
    assert (C400 : cell s6a_segs M (FA + 400) 8 (S + 144)) by tb_fs.
    assert (WF88 : forall x : word, FA + 88 <= bv_unsigned x < FA + 96 -> M x <> None)
      by (intros y Hy; apply (bm_map_f _ _ _ _ HM); lia).
    assert (WF56 : forall x : word, FA + 56 <= bv_unsigned x < FA + 64 -> M x <> None)
      by (intros y Hy; apply (bm_map_f _ _ _ _ HM); lia).
    assert (WS : forall x : word, S + 144 <= bv_unsigned x < S + 160 -> M x <> None)
      by (intros y Hy; apply (bm_map_S _ _ _ _ HM); lia).
    set (w := b_w bx) in *.
    set (hold := ir_hold (w_r w)) in *. set (bits := ir_bits (w_r w)) in *.
    destruct (hw_vals w ltac:(lia) ltac:(lia)) as (Enl & End & Enc & Eh & Eb).
    fold hold bits in Enl, End, Enc, Eh, Eb.
    assert (Ph : 2 ^ bits <= 2 ^ 64) by (apply Z.pow_le_mono_r; lia).
    assert (Hh64 : 0 <= hold < 2 ^ 64) by lia.
    pose proof (t14_mem bx I0 M ((S + 148) / 2 ^ 3 + 2147450880) ((S + 152) / 2 ^ 3 + 2147450880)
                  (hold mod 2 ^ 5 + 257) (hold mod 2 ^ 10 / 2 ^ 5 + 1) (hold mod 2 ^ 14 / 2 ^ 10 + 4) HM) as HM5.
    set (M5 := wbytes (wbytes (wbytes (wbytes (wbytes M (zw (FA + 88)) (Z_to_le_bytes 8 ((S + 148) / 2 ^ 3 + 2147450880)))
                                              (zw (S + 148)) (Z_to_le_bytes 4 (hold mod 2 ^ 5 + 257)))
                                      (zw (FA + 56)) (Z_to_le_bytes 8 ((S + 152) / 2 ^ 3 + 2147450880)))
                              (zw (S + 152)) (Z_to_le_bytes 4 (hold mod 2 ^ 10 / 2 ^ 5 + 1)))
                      (zw (S + 144)) (Z_to_le_bytes 4 (hold mod 2 ^ 14 / 2 ^ 10 + 4))) in *.
    assert (MF5 : ib_mframe v M M5) by (subst M5; tb_mfo 3; tb_mfo 3; tb_mfo 0; tb_mfo 3; tb_mfw 0).
    assert (CL5 : cell s6a_segs M5 (FA + 376) 8 (ir_left (w_r w))).
    { subst M5. repeat (apply cell_write_other; [| tb_len ..]). exact CL. }
    assert (CP5 : cell s6a_segs M5 (FA + 328) 8 (bc_W v + ir_put (w_r w))).
    { subst M5. repeat (apply cell_write_other; [| tb_len ..]). exact CP. }
    assert (C176_5 : cell s6a_segs M5 (FA + 176) 8 (Z.shiftr (S + 108) 3)).
    { subst M5. repeat (apply cell_write_other; [| tb_len ..]). exact C176. }
    assert (C112_5 : cell s6a_segs M5 (FA + 112) 8 (Z.shiftr (S + 136) 3)).
    { subst M5. repeat (apply cell_write_other; [| tb_len ..]). exact C112. }
    split.
    - (* too many symbols: BAD *)
      intros Hck.
      assert (Hbad : 29 < hold mod 2 ^ 5 \/ (hold mod 2 ^ 5 <= 29 /\ 30 <= hold mod 2 ^ 10 / 2 ^ 5)).
      { rewrite Enl, End in Hck. apply Bool.orb_true_iff in Hck. destruct Hck as [H|H]; apply Z.ltb_lt in H; lia. }
      assert (ShZ : cell s6a_segs M (shadow_of (ZP + 48)) 1 0)
        by (apply (shz0_cell s6a_segs M ZP 112); [lia | lia | lia | exact ZZ | lia]).
      assert (Sh8 : cell s6a_segs M (shadow_of (S + 8)) 1 0)
        by (apply (shz0_cell s6a_segs M S 7176); [lia | lia | lia | exact ZS | lia]).
      (* BOTH (b3): the both BAD path reads neither left nor put *)
      destruct (tab_cnt_bad M R FA S hold bits F9 F23 V25 V21 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) Hh64 ltac:(lia)
                  DS Am_S (bc_sp v - FA) Am_F ltac:(lia) ZS C232 C192 C416 C400 WF88 WF56 WS RNG FpF FpS FpSs
                  ZP Hbad ltac:(lia) CZ3 DZS DZF Am_Z
                  ltac:(tb_fs) ShZ ltac:(tb_fs) ltac:(tb_fs) Sh8 ltac:(tb_fs) ltac:(tb_fs)
                  ltac:(intros y Hy; apply (bm_map_Z _ _ _ _ HM); lia)
                  ltac:(intros y Hy; apply (bm_map_S _ _ _ _ HM); lia) FpZ FpZs)
        as (R1 & MS & R1_25 & R1_21 & FR1).
      set (M7 := wbytes (wbytes M5 (zw (ZP + 48)) (Z_to_le_bytes 8 tab_msg_cnt)) (zw (S + 8)) (Z_to_le_bytes 4 BAD)).
      exists R1, M7. split; [exact MS|].
      split; [eapply (ib_mframe_trans v); [exact MF5 | subst M7; tb_mfo 3; tb_mfw 4]|].
      split.
      { (* msg and mode over the five stores' IBMEM *)
        pose proof (ibmem_sf v _ _ _ HM5) as SF5. fold w in SF5.
        destruct SF5 as (Smode & Slast & Sws & Swh & Swp & Swin & Stabs & Sarrs).
        apply (ibmem_sstore v bx _ I0 M5 M7 C HM5); [intros x Hx; subst M7; apply wbytes_grows, wbytes_grows, Hx
                                                   | | | | reflexivity | reflexivity | reflexivity | reflexivity].
        - intros x X1 X2. subst M7. rewrite !wbytes_inside; rewrite ?length_Z_to_le_bytes; first [reflexivity | tb_zl].
        - assert (Es : w_s (tab_badw (tab_hw w))
                         = iset_mode (iset_ncode (iset_ndist (iset_nlen (w_s w) (is_nlen (w_s (tab_hw w))))
                                                             (is_ndist (w_s (tab_hw w)))) (is_ncode (w_s (tab_hw w)))) BAD)
            by reflexivity.
          rewrite Es. unfold ib_sfields.
          cbn [is_mode is_last is_wsize is_whave is_window is_lencode is_distcode is_lenbits is_distbits is_codes iset_mode
               iset_ncode iset_ndist iset_nlen].
          subst M7.
          split; [apply cell_write_same; lia|].
          split; [apply cell_write_other; [apply cell_write_other; [exact Slast | ..] | ..]; tb_len|].
          split; [apply cell_write_other; [apply cell_write_other; [exact Sws | ..] | ..]; tb_len|].
          split; [apply cell_write_other; [apply cell_write_other; [exact Swh | ..] | ..]; tb_len|].
          split; [apply cell_write_other; [apply cell_write_other; [exact Swp | ..] | ..]; tb_len|].
          split; [apply cells_write_other; [apply cells_write_other; [exact Swin | ..] | ..]; tb_len|].
          split; [intros Hm; exfalso; vm_compute in Hm; discriminate Hm|].
          apply (ibarrs_wbytes v); [lia | lia | lia | tb_len | tb_len | tb_len |].
          apply (ibarrs_wbytes v); [lia | lia | lia | tb_len | tb_len | tb_len | exact Sarrs].
        - exists tab_msg_cnt. subst M7. apply cell_write_other; [apply cell_write_same; lia | ..]; tb_len. }
      split.
      { unfold IBHEAD, IBFIX. rewrite !FR1 by reflexivity. repeat split; assumption. }
      split.
      { unfold IBVARS. cbv zeta. cbn [tab_badw w_r wset_s wset_c]. rewrite Eh, Eb.
        change (ir_have (w_r (tab_hw w))) with (ir_have (w_r w)).
        split; [exact R1_25|]. split; [exact R1_21 | rewrite FR1 by reflexivity; exact V24]. }
      (* BOTH (b3): no store of left on this path: its cell is carried across the msg and the mode *)
      change (ir_left (w_r (tab_badw (tab_hw w)))) with (ir_left (w_r w)).
      subst M7. apply cell_write_other; [apply cell_write_other; [exact CL5 | ..] | ..]; tb_len.
    - (* the counts are in range: the order loop *)
      intros Hck.
      assert (Hok : hold mod 2 ^ 5 <= 29 /\ hold mod 2 ^ 10 / 2 ^ 5 < 30).
      { rewrite Enl, End in Hck. apply Bool.orb_false_iff in Hck. destruct Hck as [H1 H2].
        apply Z.ltb_ge in H1. apply Z.ltb_ge in H2. lia. }
      destruct (tab_cnt_ok M R FA S hold bits F9 F23 V25 V21 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) Hh64 ltac:(lia)
                  DS Am_S (bc_sp v - FA) Am_F ltac:(lia) ZS C232 C192 C416 C400 WF88 WF56 WS RNG FpF FpS FpSs
                  (proj1 Hok) (proj2 Hok))
        as (R1 & MS & R1_25 & R1_21 & R1_20 & R1_6 & R1_27 & R1_18 & FR1).
      set (w2 := tab_h0 (tab_hw w)).
      (* BOTH (b3): have = 0 follows the five stores at once *)
      pose proof (ibmem_sfree_a v C bx I0 M5 (S + 156) (Z_to_le_bytes 4 0) HM5 ltac:(lia) ltac:(tb_len)) as HM6.
      set (M6 := wbytes M5 (zw (S + 156)) (Z_to_le_bytes 4 0)) in *.
      assert (HMw : IBMEM v (bset_w bx w2) I0 M6).
      { apply ibmem_ws; [exact HM6 | | reflexivity | reflexivity | reflexivity | reflexivity].
        exact (ibmem_sf v _ _ _ HM6). }
      assert (Ew2h : is_have (w_s w2) = 0) by reflexivity.
      assert (Ew2 : ir_hold (w_r w2) = hold / 2 ^ 14 /\ ir_bits (w_r w2) = bits - 14 /\ ir_have (w_r w2) = ir_have (w_r w)
                    /\ ir_next (w_r w2) = ir_next (w_r w) /\ ic_input (w_c w2) = ic_input (w_c w)
                    /\ ir_left (w_r w2) = ir_left (w_r w)
                    /\ is_ncode (w_s w2) = hold mod 2 ^ 14 / 2 ^ 10 + 4 /\ is_nlen (w_s w2) = hold mod 2 ^ 5 + 257
                    /\ is_ndist (w_s w2) = hold mod 2 ^ 10 / 2 ^ 5 + 1).
      { subst w2. unfold tab_h0. cbn [w_s w_r w_c wset_s is_ncode is_nlen is_ndist iset_have].
        rewrite Enc, Enl, End, Eh, Eb. repeat split; reflexivity. }
      destruct Ew2 as (Q26 & Q18 & Q21 & Qnx & Qin & Qlf & Qnc & Qnl & Qnd).
      exists R1, M6. split; [exact MS|].
      split; [eapply (ib_mframe_trans v); [exact MF5 | subst M6; tb_mfw 3]|].
      unfold olr. rewrite b_w_bset.
      split; [exact HMw|]. split; [unfold IBFIX; rewrite !FR1 by reflexivity; exact HF|].
      split.
      { unfold IBVARS3. rewrite Q26, Q18, Q21. split; [exact R1_25|].
        split; [exact R1_21 | rewrite FR1 by reflexivity; exact V24]. }
      split.
      { unfold tcells. rewrite Qnc, Qnl, Qnd, Ew2h. subst M6 M5.
        split; [repeat (apply cell_write_other; [| tb_len ..]); apply cell_write_same; lia|].
        split; [repeat (apply cell_write_other; [| tb_len ..]); apply cell_write_same; lia|].
        split; [repeat (apply cell_write_other; [| tb_len ..]); apply cell_write_same; lia|].
        apply cell_write_same; lia. }
      split; [rewrite Qlf; subst M6; apply cell_write_other; [exact CL5 | ..]; tb_len|].
      split.
      { unfold tfr. split; [|split; [|split]].
        - subst M6 M5. repeat (apply cell_write_other; [| tb_len ..]); apply cell_write_same; lia.
        - subst M6 M5. repeat (apply cell_write_other; [| tb_len ..]); apply cell_write_same; lia.
        - subst M6. apply cell_write_other; [exact C176_5 | ..]; tb_len.
        - subst M6. apply cell_write_other; [exact C112_5 | ..]; tb_len. }
      split; [rewrite Qlf; exact Hlf|].
      split.
      { change (ir_put (w_r w2)) with (ir_put (w_r w)).
        subst M6. apply cell_write_other; [exact CP5 | ..]; tb_len. }
      split; [exact R1_20|]. split; [exact R1_6|]. split; [exact R1_18|].
      split; [rewrite FR1 by reflexivity; exact G19|].
      split; [exact R1_27|]. split; [rewrite FR1 by reflexivity; exact G17|].
      split; [rewrite FR1 by reflexivity; exact G28|].
      rewrite Ew2h, Qnc, Q26, Q18, Q21, Qnx, Qin.
      pose proof (Z.mod_pos_bound hold (2 ^ 14) ltac:(lia)).
      assert (B14 : 0 <= hold mod 2 ^ 14 / 2 ^ 10 < 16) by (split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]).
      split; [lia|]. split; [lia|]. split; [lia|].
      split.
      { split; [apply Z.div_pos; lia|]. apply Z.div_lt_upper_bound; [lia|].
        rewrite <- Z.pow_add_r by lia. replace (14 + (bits - 14)) with bits by lia. lia. }
      exact Hin.
  Qed.
End T14.
End FXG.
