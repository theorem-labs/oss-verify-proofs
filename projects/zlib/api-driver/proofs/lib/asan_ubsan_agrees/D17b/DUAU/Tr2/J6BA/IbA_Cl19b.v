(*            (shared C5               , rules                ):                               ,                 11-15 text                            (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*                             (      ): over                                                              1 border Require(s) re-pointed at the twin's D17b/ texts, 12 line(s) changed; nothing else differs *)
(* DRAFT of the both twin (b3, seat of             ): NOT BUILT, NOT REVIEWED. Made by                   from the ASan template                  (md5         ) with the patch list                            (1 patches). The tables after CODELENS on the both image, LENS built: td_call composes the both IbA_Tab7a.tab_lens_ok and the inflate_table contract. drel is RE-STATED: IbA_Tab13a.tkeepc in the place of tkeepL, and the ASan register conjuncts x19 = left, x26 = in() are DROPPED (frame cells in the both image). td_call keeps its words. The header's words are the template's and STALE. *)
(* ZIB_A, arm group TABLE (       ,           ): the tables after CODELENS, third part (the rest of J6BP/IbA_Cl19p):
   LENS built: distcode = next, distbits = 6 and the call of inflate_table(DISTS) (td_call, through itcall_ib) to its
   return tab_DR (drel).
   zlib 1.4 (                       ): drel holds IBVARS3, s3 = left, s10 = in() and put's frame cell (tkeepL). *)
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
  InflateFast InflateArms InfBack InflateGarbBase InflateInv InflateInvTab InflateInvDec InfBackClinv InfBackTabs.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require DAUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowE1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowSym.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S Require Import InflMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require Callee6i.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require ZArmsGen.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require IbA_Sto6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbLib6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbMem6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbPull6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbIn6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_Tab0a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_TabMa. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_Tab1a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_Tab3a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_Tab6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_Tab7a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_Tab8a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_Tab9a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_Tab11a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_Tab12a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_TabFa. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_TabIa. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_FrSa. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_Tab13a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_Tab16a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_Cl2a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_ClMa. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_ClM3a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_Cl9a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_Cl12a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_Cl18a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_Cl19a.
Import ListNotations.
Local Open Scope Z_scope.
#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Strategy opaque [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Inftrees.inflate_table].

Local Ltac ckz := cbn [Z.of_nat Pos.of_succ_nat Pos.succ]; lia.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

Section ClTabD2.
  Variable v : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.ibcv.
  Hypothesis C : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.ibctx v.
  Variable RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint.
  Hypothesis FP : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbFp6a.IBFP v RNG.
  Variable HP : (word -> option byte) -> Prop.
  Hypothesis HP_mf : forall M M', HP M -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.ib_mframe v M M' -> HP M'.
  Context {SCR : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.franges}.
  Hypothesis ITC : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_TabIa.itcall_ib v HP RNG SCR.
  Local Abbreviation FA := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.fa_of (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.bc_sp v)).
  Local Abbreviation S := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.bc_S v).
  Local Abbreviation CP := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.bc_CP v).
  Local Abbreviation ZP := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.bc_ZP v).

  (** at inflate_table(DISTS)'s return (tab_DR). BOTH (b3): IbA_Tab13a.tkeepc (no register holds left or in():
      frame cells 376 / 448) *)
  Definition drel (bx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.ibst) (I0 : Z) (R : bvmap 5 word) (M : word -> option byte) : Prop :=
    let w := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w bx in let s := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_s w in let r := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_ClM3a.lt_itr w in let w1 := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_ClM3a.lt_itw w r in let r2 := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_ClM3a.dt_itr w1 in
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.IBMEM v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.bset_w bx (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.wset_s w1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iset_work (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iset_codes (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_s w1) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Callee6i.it_tbl r2)) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Callee6i.it_work r2)))) I0 M
    /\ HP M /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.IBFIX v R /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_Tab8a.IBVARS3 w R /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_Tab13a.tkeepc v w R M /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_Tab13a.tfr2 v M
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Callee6i.it_ret r2)
    /\ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Callee6i.it_ret r2 = 0 \/ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Callee6i.it_ret r2 = 1 \/ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Callee6i.it_ret r2 = -1)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (S + 120) 8 (S + 1384) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (S + 128) 8 (S + 1384 + 4 * OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Callee6i.it_table r)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (S + 136) 4 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Callee6i.it_bits r) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (S + 140) 4 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Callee6i.it_bits r2)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (S + 160) 8 (S + 1384 + 4 * OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Callee6i.it_table r2)
    /\ 1 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Callee6i.it_bits r <= 15 /\ 2 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Callee6i.it_table r <= 852
    /\ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Callee6i.it_ret r2 = 0 -> 1 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Callee6i.it_bits r2 <= 15).

  (** LENS built: the second call's site and inflate_table(DISTS) *)
  Lemma td_call : forall (bx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.ibst) (I0 : Z) (R : bvmap 5 word) (M : word -> option byte),
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_Cl18a.lrel v HP bx I0 R M -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_mode (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_s (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w bx)) = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.TABLE -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBackClinv.bk_clinv (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_s (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w bx)) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_nlen (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_s (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w bx)) + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_ndist (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_s (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w bx)) <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_have (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_s (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w bx)) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Callee6i.it_ret (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_ClM3a.lt_itr (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w bx)) = 0 ->
    exists R2 M2, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_Tab7a.tab_LR) M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_Tab7a.tab_DR) M2 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_FrSa.ib_mframeS v SCR M M2 /\ drel bx I0 R2 M2.
  Proof using C FP HP_mf ITC.
    fp_ctx v C RNG FP.
    intros bx I0 R M HL Hm HI Hge Hr0.
    destruct HL as (HM & HPM & HF & HV & TK & T2 & TC & G10 & G18 & Hrt & C144 & C120 & C104 & Hok).
    pose proof (bx_sp v C) as (Csp1 & Csp2 & Csp3 & Csp4). pose proof (bx_S v C) as (CS1 & CS2 & CS3).
    pose proof (bx_am v C) as (Am_C & Am_F & Am_N & Am_Z & Am_S & _).
    pose proof (fa_of_bounds (bc_sp v)) as (Fa1 & Fa2). unfold IB_SAVE in *.
    assert (S47 : S + 7176 <= 2 ^ 47) by (clear - Am_S; unfold amem_rng, SHB, HIGHMEM_LO in Am_S; lia).
    assert (DS : S + 7176 <= FA \/ FA + 504 <= S).
    { assert (P : forall x, S <= x < S + 7176 -> ~ (FA <= x < FA + (bc_sp v - FA))).
      { intros x Hx. pose proof (proj1 (proj2 (bx_d_sS v C x Hx))) as H. lia. }
      pose proof (ptw_iv S 7176 FA (bc_sp v - FA) ltac:(lia) ltac:(lia) P). lia. }
    pose proof (bm_fr _ _ _ _ HM) as Hfr. pose proof (bm_sh _ _ _ _ HM) as (_ & _ & ZS & _).
    pose proof HF as (F2 & F8 & F9 & F23 & F3 & F4).
    pose proof TK as (T27 & T19 & CL & (T88 & T56 & T176 & T112) & Hlf & CPt & Hb & Hh & Hin).
    pose proof T2 as (U8 & U272 & U264).
    pose proof TC as (A128 & A132 & A136 & A140).
    pose proof HI as (Hnl & Hnd & Hhv & _ & _ & Hlb & L15 & _).
    (* BOTH (b3): the second call site's frame slots by their both numbers; slot 424 holds lnot lens, read as an
       unsigned cell *)
    assert (C240 : cell s6a_segs M (FA + 240) 8 (S + 128)) by tb_fs.
    assert (C80 : cell s6a_segs M (FA + 80) 8 (S + 160)) by tb_fs.
    assert (C184f : cell s6a_segs M (FA + 184) 8 (S + 140)) by tb_fs.
    assert (C192n : cell s6a_segs M (FA + 192) 8 (S + 152)) by tb_fs.
    assert (C432 : cell s6a_segs M (FA + 432) 8 (S + 168)) by tb_fs.
    assert (C72 : cell s6a_segs M (FA + 72) 8 (S + 808)) by tb_fs.
    assert (C424n : cell s6a_segs M (FA + 424) 8 (- (S + 168) - 1)) by tb_fs.
    assert (C424 : cell s6a_segs M (FA + 424) 8 (2 ^ 64 - (S + 168) - 1)).
    { replace (2 ^ 64 - (S + 168) - 1) with ((- (S + 168) - 1) mod 2 ^ 64)
        by (symmetry; apply (Z.mod_unique _ _ (-1)); lia).
      unfold cell in C424n |- *. rewrite Z_to_le_bytes_mod64 by lia. exact C424n. }
    assert (WT : forall x : word, S + 128 <= bv_unsigned x < S + 144 -> M x <> None)
      by (intros y Hy; apply (bm_map_S _ _ _ _ HM); lia).
    assert (HFA : 0 < FA < 2 ^ 59) by lia. assert (HS : 0 < S < 2 ^ 47) by lia.
    assert (HFN : 504 <= bc_sp v - FA) by lia.
    assert (AmF : amem_rng FA (bc_sp v - FA)) by (clear - Am_F Fa1 Fa2; unfold amem_rng in *; lia).
    pose proof (bx_ZP v C) as (CZ1 & CZ2 & CZ3). pose proof (bx_d_ZS v C) as DZS.
    assert (Z47 : ZP + 112 <= 2 ^ 47) by (clear - Am_Z; unfold amem_rng, SHB, HIGHMEM_LO in Am_Z; lia).
    assert (HZ : 0 < ZP < 2 ^ 47) by lia.
    assert (DZF : ZP + 112 <= FA \/ FA + (bc_sp v - FA) <= ZP).
    { assert (P : forall x, ZP <= x < ZP + 112 -> ~ (FA <= x < FA + (bc_sp v - FA))).
      { intros x Hx. pose proof (proj1 (proj2 (bx_d_sZ v C x Hx))) as H. lia. }
      exact (ptw_iv ZP 112 FA (bc_sp v - FA) ltac:(lia) ltac:(lia) P). }
    pose proof (bm_sh _ _ _ _ HM) as (_ & _ & _ & ZZ & _).
    assert (C184 : cell s6a_segs M (FA + 208) 8 (shadow_of (ZP + 48))) by tb_fs.
    assert (C192 : cell s6a_segs M (FA + 200) 8 (ZP + 48)) by tb_fs.
    assert (C368 : cell s6a_segs M (FA + 384) 8 (shadow_of (S + 8))) by tb_fs.
    assert (C376 : cell s6a_segs M (FA + 392) 8 (S + 8)) by tb_fs.
    assert (Cbad : cell s6a_segs M (FA + 280) 8 BAD) by tb_fs.
    assert (ShZ : cell s6a_segs M (shadow_of (ZP + 48)) 1 0)
      by (apply (shz0_cell s6a_segs M ZP 112); [lia | lia | lia | exact ZZ | lia]).
    assert (Sh8 : cell s6a_segs M (shadow_of (S + 8)) 1 0)
      by (apply (shz0_cell s6a_segs M S 7176); [lia | lia | lia | exact ZS | lia]).
    assert (WZ : forall x : word, ZP + 48 <= bv_unsigned x < ZP + 56 -> M x <> None)
      by (intros y Hy; apply (bm_map_Z _ _ _ _ HM); lia).
    assert (W8 : forall x : word, S + 8 <= bv_unsigned x < S + 12 -> M x <> None)
      by (intros y Hy; apply (bm_map_S _ _ _ _ HM); lia).
    set (w := b_w bx) in *. set (s := w_s w) in *.
    destruct (lt_itr w) as [[[[rt tbl] nx] lb] wk] eqn:Er.
    cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Callee6i.it_ret OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Callee6i.it_tbl OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Callee6i.it_table OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Callee6i.it_bits OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Callee6i.it_work fst snd] in *.
    subst rt. destruct (Hok eq_refl) as (Hlb1 & Hnx1). clear Hok Hrt.
    assert (E10 : getr R 10 = zw 0) by exact G10.
    (* BOTH (b3): the call site reads &nlen from s2 = x18 and nlen's / ndist's shadow bytes through frames 88 / 56 *)
    assert (Hnx48 : 0 <= S + 1384 + 4 * nx < 2 ^ 48) by lia.
    pose proof (tab_lens_ok M R FA S ZP (bc_sp v - FA)) as W.
    clA_feed W.
    specialize (W (S + 1384 + 4 * nx) (is_nlen s) (is_ndist s)). clA_feed W.
    destruct W as (R1 & MS1 & R1_10 & R1_11 & R1_12 & R1_13 & R1_14 & R1_15 & R1_1 & FR1).
    (* lia below sees only the separations it needs (each disjunction in sight doubles its work) *)
    clear DZS DZF.
    pose proof (ibmem_ltw v C bx I0 M 0 nx lb tbl wk Hm HM) as HMl. fold w s in HMl.
    set (w1 := lt_itw w (0, tbl, nx, lb, wk)) in *.
    assert (Hm1 : is_mode (w_s w1) <> LEN) by (subst w1; cbn [lt_itw w_s wset_r wset_s is_mode iset_work iset_lenbits
                                                 iset_next iset_lencode iset_codes]; fold s; rewrite Hm; unfold TABLE, LEN; lia).
    pose proof (ibmem_stab_a v C (bset_w bx w1) I0 M (S + 128) (Z_to_le_bytes 8 (S + 1384 + 4 * nx)) HMl
                  ltac:(rewrite b_w_bset; exact Hm1) ltac:(lia) ltac:(tb_len)) as H1.
    pose proof (ibmem_stab_a v C (bset_w bx w1) I0 _ (S + 140) (Z_to_le_bytes 4 6) H1
                  ltac:(rewrite b_w_bset; exact Hm1) ltac:(lia) ltac:(tb_len)) as HM1.
    set (M1 := wbytes (wbytes M (zw (S + 128)) (Z_to_le_bytes 8 (S + 1384 + 4 * nx))) (zw (S + 140)) (Z_to_le_bytes 4 6))
      in *.
    assert (MF1 : ib_mframe v M M1)
      by (subst M1; apply (ib_mframe_trans v _ (wbytes M (zw (S + 128)) (Z_to_le_bytes 8 (S + 1384 + 4 * nx))) _);
          clA_mfr 3).
    assert (CK1 : forall (a : Z) (k : nat) (x : Z), 0 <= a -> a + Z.of_nat k <= 2 ^ 64 ->
                    (a + Z.of_nat k <= S + 128 \/ S + 136 <= a) -> (a + Z.of_nat k <= S + 140 \/ S + 144 <= a) ->
                    cell s6a_segs M a k x -> cell s6a_segs M1 a k x).
    { intros a k x Ha0 Ha1 D3 D4 Cx. subst M1.
      repeat (apply cell_write_other; [| rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ];
                                          clear - Ha0 Ha1 D3 D4 HS S47; lia ..]).
      exact Cx. }
    assert (C112' : cell s6a_segs M1 (S + 128) 8 (S + 1384 + 4 * nx)).
    { subst M1. apply cell_write_other; [apply cell_write_same; lia | ..]; tb_len. }
    assert (C124' : cell s6a_segs M1 (S + 140) 4 6) by (subst M1; apply cell_write_same; lia).
    assert (C144' : cell s6a_segs M1 (S + 160) 8 (S + 1384 + 4 * nx)) by (apply CK1; [ckz .. | exact C144]).
    assert (RET : ret_ok (zw tab_DR)) by (unfold tab_DR, ret_ok, v_jalr, jalr_tgtZ; apply bv_eq; vm_compute; reflexivity).
    (* DISTS's arguments as w1's fields, so that the call's table term is dt_itr w1 syntactically (a conversion
       through inflate_table, opaque or not, can evaluate it: 930 s) *)
    assert (Enl1 : is_nlen (w_s w1) = is_nlen s) by reflexivity.
    assert (End1 : is_ndist (w_s w1) = is_ndist s) by reflexivity.
    assert (Enx1 : is_next (w_s w1) = nx) by reflexivity.
    assert (Elen1 : is_lens (w_s w1) = is_lens s) by reflexivity.
    destruct (ITC (bset_w bx w1) I0 M1 R1 DISTS (is_nlen (w_s w1)) (is_ndist (w_s w1)) (is_next (w_s w1)) 6 (S + 140)
                (zw tab_DR) HM1
                (HP_mf M M1 HPM MF1) ltac:(unfold IBFIX; clA_keepr; exact HF)
                ltac:(rewrite b_w_bset; subst w1; cbn [lt_itw w_s wset_r wset_s is_mode iset_work iset_lenbits
                                                     iset_next iset_lencode iset_codes]; exact Hm)
                R1_10 ltac:(rewrite R1_11, Enl1; f_equal; lia) ltac:(rewrite End1; exact R1_12) R1_13 R1_14 R1_15 R1_1
                RET ltac:(right; reflexivity)
                ltac:(rewrite Enx1; exact C144') C124' ltac:(rewrite Enl1; lia) ltac:(rewrite Enl1, End1; lia)
                ltac:(rewrite End1; lia)
                ltac:(intros s0 Hs0; rewrite b_w_bset, Elen1, Enl1; rewrite End1 in Hs0;
                      pose proof (L15 (is_nlen s + s0) ltac:(lia)); lia)
                ltac:(intros E; discriminate E) ltac:(intros _; rewrite End1; lia) ltac:(lia) ltac:(rewrite Enx1; lia)
                ltac:(rewrite Enx1; cbn [InftreesCoverage.it_room]; unfold ENOUGH_DISTS; lia))
      as (R2 & M2 & MS2 & R2_10 & Hrt2 & FR2 & HM2 & HP2 & C144'' & C124'' & Hok2 & MF2 & KP2).
    cbv zeta in Hok2, HM2, R2_10, Hrt2, C144'', C124''.
    rewrite ?b_w_bset in Hok2, HM2, R2_10, Hrt2, C144'', C124''.
    rewrite ?bset_w_twice in HM2.
    change (inflate_table DISTS (is_lens (w_s w1)) (is_nlen (w_s w1)) (is_ndist (w_s w1)) (is_codes (w_s w1))
                          (is_next (w_s w1)) 6 (is_work (w_s w1))) with (dt_itr w1)
      in Hok2, HM2, R2_10, Hrt2, C144'', C124''.
    rewrite Enx1 in Hok2.
    assert (CK2 : forall (a : Z) (k : nat) (x : Z), (FA <= a /\ a + Z.of_nat k <= bc_sp v \/ S <= a /\ a + Z.of_nat k <= S + 7176) ->
                    (a + Z.of_nat k <= S + 808 \/ S + 7176 <= a) -> (a + Z.of_nat k <= S + 160 \/ S + 168 <= a) ->
                    (a + Z.of_nat k <= S + 140 \/ S + 144 <= a) ->
                    cell s6a_segs M1 a k x -> cell s6a_segs M2 a k x).
    { intros a k x Ha D1 D2 D3 Cx. apply (cell_eq_on M1 M2); [clear - Ha HS S47 Fa1 Fa2 Csp1 Csp2 Csp4; lia | clear - Ha HS S47 Fa1 Fa2 Csp1 Csp2 Csp4; lia | | exact Cx].
      intros y Hy. apply KP2; [clear - Ha Hy; lia | cbn [in_franges]; clear - D1 D2 D3 Hy; lia]. }
    assert (CK : forall (a : Z) (k : nat) (x : Z), (FA <= a /\ a + Z.of_nat k <= bc_sp v \/ S <= a /\ a + Z.of_nat k <= S + 7176) ->
                   (a + Z.of_nat k <= S + 128 \/ S + 136 <= a) -> (a + Z.of_nat k <= S + 140 \/ S + 144 <= a) ->
                   (a + Z.of_nat k <= S + 160 \/ S + 168 <= a) -> (a + Z.of_nat k <= S + 808 \/ S + 7176 <= a) ->
                   cell s6a_segs M a k x -> cell s6a_segs M2 a k x).
    { intros a k x Ha D3 D4 D5 D6 Cx. apply CK2; [exact Ha | exact D6 | exact D5 | exact D4 |].
      apply CK1; [clear - Ha HS S47 Fa1 Fa2 Csp1 Csp2 Csp4; lia | clear - Ha HS S47 Fa1 Fa2 Csp1 Csp2 Csp4; lia
                 | exact D3 | exact D4 | exact Cx]. }
    assert (Kq : forall q : reg, reg_in q it_clob_ib = false -> reg_in q [1; 10; 11; 12; 13; 14; 15]%bv = false ->
                 getr R2 q = getr R q).
    { intros q Q1 Q2. rewrite (FR2 q Q1). exact (FR1 q Q2). }
    exists R2, M2. split; [exact (mstepsF_trans s6a_segs RNG _ _ _ MS1 MS2)|].
    split; [exact (ib_mframeS_trans_l v SCR _ _ _ MF1 MF2)|].
    unfold drel. fold w s. rewrite Er. fold w1.
    split; [exact HM2|]. split; [exact HP2|].
    split; [unfold IBFIX; rewrite !Kq by reflexivity; exact HF|].
    split; [unfold IBVARS3; rewrite !Kq by reflexivity; exact HV|].
    split.
    { unfold tkeepc. cbv zeta.
      split; [rewrite Kq by reflexivity; exact T27|]. split; [rewrite Kq by reflexivity; exact T19|].
      split; [apply CK; [ckz .. | exact CL]|].
      split; [split; [|split; [|split]]; (apply CK; [ckz .. | assumption])|].
      split; [exact Hlf|]. split; [apply CK; [ckz .. | exact CPt]|].
      split; [exact Hb|]. split; [exact Hh | exact Hin]. }
    split; [split; [|split]; (apply CK; [ckz .. | assumption])|].
    split; [exact R2_10|].
    split; [exact Hrt2|].
    split; [apply CK; [ckz .. | exact C104]|].
    split; [apply CK2; [ckz .. | exact C112']|].
    split; [apply CK; [ckz .. | exact C120]|].
    split; [exact C124''|]. split; [exact C144''|].
    cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Callee6i.it_bits OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Callee6i.it_table fst snd].
    split; [exact Hlb1|]. split; [cbn [InftreesCoverage.it_room] in Hnx1; unfold ENOUGH_LENS in Hnx1; lia|].
    intros Hr2. destruct (Hok2 Hr2) as (Hb2 & _). exact Hb2.
  Qed.
End ClTabD2.
End FXG.
