(*            (shared C5               , rules                ):                                ,                 11-15 text                             (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* DRAFT of the both twin (b3, seat of             ): NOT BUILT, NOT REVIEWED. Made by                   from the ASan template                   (md5         ) with the patch list                             (19 patches). in() serving at TABLE's NEEDBITS(14), composed over the both IbA_Tab1a / Tab8a / Tab14a: tab_res_N's premises are the both tab_need's leave post (x25, x21, x18 = bits, x19 = (S + 120) >> 3; frames 376 / 176 / 112 / 328); x17 and x28 come from the both return leg (it takes x9 and frame cell 472). inc differs by the cell number. tab_res_N is RE-STATED. The header's words are the template's and STALE. *)
(* ZIB_A, arm group TABLE (       ,           ): the ASan twin of                  in() serves at TABLE's NEEDBITS(14)
   (tab_res_N, g-residue's IbA_Sto12a.sto_rerun's twin). The model reruns back_table_am on the refilled input; its
   NEEDBITS(14) first retakes the bytes the C already holds in hold (pulls), then goes on with in()'s bytes exactly as
   the C does. From in()'s entry to the ends of the rerun: CODELENS' loop head, BAD, or in() asked again (from
   NEEDBITS(14) or from the order loop: the in-call relation inc, all the null path needs). At the call (IbA_Tab8a's
   leave post) s3 = bits; in() keeps it, and IbA_Tab1a.tab_ret_h / tab_ret_e take the first byte. *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbLib6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbMem6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbPull6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbMono6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbIn6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbInS6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_Tab0a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_TabMa. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_TabM2a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_TabM3a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_TabM5a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_Tab10a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_Tab1a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_Tab2a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_Tab3a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_Tab4a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_Tab5a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_Tab6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_Tab8a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_Tab9a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_Tab11a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_Tab12a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_TabIa. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_FrSa. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_Tab13a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_Tab14a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_Tab15a.
Import ListNotations.
Local Open Scope Z_scope.
#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Strategy opaque [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Inftrees.inflate_table].

(* g-residue's IbA_Sto12a: a kept register through the keep lists; a store ib_mframe lets change, by its disjunct *)
Local Ltac keepr :=
  repeat match goal with
  | H : forall q, @?P q -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr ?R' q = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr ?R q |- context [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr ?R' ?r] => rewrite (H r) by reflexivity
  | H : forall q, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr ?R' q = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr ?R q |- context [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr ?R' ?r] => rewrite (H r)
  end.
Local Ltac pickr k :=
  lazymatch k with
  | 0 => left | 1 => right; left | 2 => right; right; left | 3 => do 3 right; left | 4 => do 4 right; left
  | 5 => do 5 right; left | 6 => do 6 right; left | 7 => do 7 right
  end.
Local Ltac mfr k :=
  apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_Sto6a.ib_mframe_w; rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.length_Z_to_le_bytes; [lia | lia | intros ? ?; pickr k; try unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.IB_CSTK; lia].

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

Section Fcell.
  Variable v : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.ibcv.
  Hypothesis C : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.ibctx v.
  Variable RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint.
  Hypothesis FP : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbFp6a.IBFP v RNG.
  Local Abbreviation FA := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.fa_of (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.bc_sp v)).
  Local Abbreviation CP := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.bc_CP v).
  Local Abbreviation NF := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.bc_NF v).
  Local Abbreviation CSP := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.bc_CSP v).
  Local Abbreviation INP := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.bc_INP v).

  (** a frame cell (below the save area's end) across in()'s served writes, a store of next, NEEDBITS's pulls *)
  Lemma fcell_in : forall (M : word -> option byte) (o val rav : Z), 0 <= o -> o + 8 <= 576 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (FA + o) 8 val ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes M (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (CSP - 8)) (Z_to_le_bytes 8 rav)) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (CP + 12)) (Z_to_le_bytes 4 1))
                          (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (NF + 32)) (Z_to_le_bytes 8 INP)) (FA + o) 8 val.
  Proof using C.
    intros M o val rav Ho1 Ho2 CL.
    pose proof (bx_sp v C) as (Csp1 & Csp2 & Csp3 & Csp4). pose proof (bx_CP v C) as (CC1 & CC2 & CC3).
    pose proof (bx_NF v C) as (CNF1 & CNF2 & CNF3). pose proof (bx_CSP v C) as (CC'1 & CC'2 & CC'3).
    pose proof (fa_of_bounds (bc_sp v)) as (Fa1 & Fa2).
    pose proof (bx_d_fN v C) as DfN. pose proof (bx_d_fC v C) as DfC. unfold IB_SAVE, IB_NFR, IB_CSTK in *.
    assert (DFC : CP + 48 <= FA \/ bc_sp v <= CP).
    { assert (P : forall x, CP <= x < CP + 48 -> ~ (FA <= x < FA + (bc_sp v - FA))).
      { intros x Hx. pose proof (proj1 (proj2 (bx_d_sC v C x Hx))) as H. lia. }
      pose proof (ptw_iv CP 48 FA (bc_sp v - FA) ltac:(lia) ltac:(lia) P). lia. }
    apply cell_write_other; [apply cell_write_other; [apply cell_write_other; [exact CL | ..] | ..] | ..];
      rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ]; lia.
  Qed.

  Lemma fcell_nx : forall (M : word -> option byte) (o val x : Z), 0 <= o -> o + 8 <= 576 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (FA + o) 8 val -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes M (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (NF + 32)) (Z_to_le_bytes 8 x)) (FA + o) 8 val.
  Proof using C.
    intros M o val x Ho1 Ho2 CL.
    pose proof (bx_sp v C) as (Csp1 & Csp2 & Csp3 & Csp4). pose proof (bx_NF v C) as (CNF1 & CNF2 & CNF3).
    pose proof (fa_of_bounds (bc_sp v)) as (Fa1 & Fa2). pose proof (bx_d_fN v C) as DfN. unfold IB_SAVE, IB_NFR in *.
    apply cell_write_other; [exact CL | ..]; rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ]; lia.
  Qed.

  Lemma fcell_ag : forall (M M' : word -> option byte) (o val : Z), 0 <= o -> o + 8 <= 576 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.agree_out [(NF + 32, 8)] M M' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (FA + o) 8 val -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M' (FA + o) 8 val.
  Proof using C.
    intros M M' o val Ho1 Ho2 AG CL.
    pose proof (bx_sp v C) as (Csp1 & Csp2 & Csp3 & Csp4). pose proof (bx_NF v C) as (CNF1 & CNF2 & CNF3).
    pose proof (fa_of_bounds (bc_sp v)) as (Fa1 & Fa2). pose proof (bx_d_fN v C) as DfN. unfold IB_SAVE, IB_NFR in *.
    eapply cell_agree_out; [exact AG | | lia | cbn [Z.of_nat Pos.of_succ_nat Pos.succ]; lia | exact CL].
    intros y Hy Hin. cbn [in_franges] in Hin. cbn [Z.of_nat Pos.of_succ_nat Pos.succ] in Hy. lia.
  Qed.

  (** in()'s served writes are in ib_mframe's ranges *)
  Lemma in_mframe : forall (M : word -> option byte) (rav : Z),
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.ib_mframe v M (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes M (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (CSP - 8)) (Z_to_le_bytes 8 rav)) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (CP + 12)) (Z_to_le_bytes 4 1))
                          (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (NF + 32)) (Z_to_le_bytes 8 INP)).
  Proof using C.
    intros M rav.
    pose proof (bx_CP v C) as (CC1 & CC2 & CC3). pose proof (bx_NF v C) as (CNF1 & CNF2 & CNF3).
    pose proof (bx_CSP v C) as (CC'1 & CC'2 & CC'3). unfold IB_NFR, IB_CSTK in *.
    apply (ib_mframe_trans v _ (wbytes (wbytes M (zw (CSP - 8)) (Z_to_le_bytes 8 rav)) (zw (CP + 12))
                                       (Z_to_le_bytes 4 1)) _); [|mfr 1].
    apply (ib_mframe_trans v _ (wbytes M (zw (CSP - 8)) (Z_to_le_bytes 8 rav)) _); [mfr 2 | mfr 5].
  Qed.
End Fcell.

Section ResN.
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
  Local Abbreviation NF := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.bc_NF v).
  Local Abbreviation CSP := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.bc_CSP v).
  Local Abbreviation INP := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.bc_INP v).

  (** in()'s entry from either of TABLE's PULLs (ra = tab_R at NEEDBITS(14), tab_OR in the order loop): what the null
      path (IbIn6a.ib_in_null_at) needs *)
  Definition inc (bx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.ibst) (I0 : Z) (R : bvmap 5 word) (M : word -> option byte) (ra : Z) : Prop :=
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.IBMEM v bx I0 M /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.IBFIX v R /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_have (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w bx)) = 0
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (FA + 376) 8 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_left (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w bx)))
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw CP /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 11 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (NF + 32) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 1 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ra
    /\ (ra = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_Tab1a.tab_R \/ ra = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_Tab3a.tab_OR).

  Lemma oll_inc : forall bx I0 R M, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_Tab9a.oll v bx I0 R M -> inc bx I0 R M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_Tab3a.tab_OR.
  Proof using.
    intros bx I0 R M (HM & HF & _ & CL & _ & _ & _ & _ & _ & H0 & _ & _ & _ & _ & G10 & G11 & G1 & _).
    unfold inc. auto 10.
  Qed.

  Lemma tab_res_N : forall (b : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.ibst) (I0 : Z) (R2 : bvmap 5 word) (M2 : word -> option byte) (w2 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iw) (bs : list Z),
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_mode (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_s (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b)) = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.TABLE -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_bits (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b)) <= 13 -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_have (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b)) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateArms.NEEDBITS_k 8 14 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b) = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ALeave w2 -> w2 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbPull6a.pulls (Z.to_nat (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_have (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b)))) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.IBMEM v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.bset_w b w2) I0 M2 -> HP M2 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.IBFIX v R2 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_have (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r w2) = 0 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R2 25 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_hold (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r w2)) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R2 21 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_bits (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r w2)) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R2 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw CP -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R2 11 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (NF + 32) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R2 1 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_Tab1a.tab_R -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R2 18 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_bits (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r w2)) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R2 19 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (Z.shiftr (S + 120) 3) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M2 (FA + 376) 8 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_left (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r w2)) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M2 (FA + 176) 8 (Z.shiftr (S + 108) 3) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M2 (FA + 112) 8 (Z.shiftr (S + 136) 3) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M2 (FA + 328) 8 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.bc_W v + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_put (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r w2)) ->
    0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_left (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r w2) < 2 ^ 63 ->
    0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_bits (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r w2) <= 13 -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_hold (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r w2) < 2 ^ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_bits (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r w2) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_bits (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r w2) = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_bits (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b)) + 8 * OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_have (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b)) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_i b = (false, bs) -> bs <> [] -> (forall j, 0 <= j < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zlength bs -> 0 <= nth (Z.to_nat j) bs 0 < 256) ->
    match OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.back_table_am (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.refill (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b) bs) with
    | OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ARun true w1 => exists R1 M1 I1, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_ib_in) M2 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_Tab6a.tab_L) M1 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
        /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_FrSa.ib_mframeS v SCR M2 M1 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_Tab13a.clr v HP (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.mkB w1 (true, bs) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_o b)) I1 R1 M1
    | OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ARun false w1 => exists R1 M1 I1, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_ib_in) M2 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
                                                         (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.pcb_disp) M1 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
        /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_FrSa.ib_mframeS v SCR M2 M1 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.IBMEM v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.mkB w1 (true, bs) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_o b)) I1 M1 /\ HP M1 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.IBHEAD v w1 R1 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.IBVARS v w1 R1
        /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M1 (FA + 376) 8 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_left (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r w1))
    | OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ALeave w1 => exists R1 M1 I1 ra, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_ib_in) M2 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
                                                        (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_ib_in) M1 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
        /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.ib_mframe v M2 M1 /\ inc (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.mkB w1 (true, bs) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_o b)) I1 R1 M1 ra /\ HP M1
    | OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ARet _ _ => False
    end.
  Proof using C FP HP_mf ITC.
    fp_ctx v C RNG FP.
    intros b I0 R2 M2 w2 bs Hm Hb0 Hhv0 EN E2 HM2 HP2 HF2 Hz2 R2_26 R2_18 R2_10 R2_11 R2_1 R2_19 R2_27
      CL2 C240 C112 CP2 Hlf Hb2 Hh2 Hbits2 Hbi Hne Hbytes.
    pose proof (bx_sp v C) as (Csp1 & Csp2 & Csp3 & Csp4). pose proof (bx_CP v C) as (CC1 & CC2 & CC3).
    pose proof (bx_NF v C) as (CNF1 & CNF2 & CNF3). pose proof (bx_INP v C) as (CI1 & CI2 & CI3).
    pose proof (bx_CSP v C) as (CC'1 & CC'2 & CC'3).
    pose proof (bx_am v C) as (Am_C & Am_F & Am_N & Am_Z & Am_S & Am_P & Am_W & Am_I & _).
    pose proof (fa_of_bounds (bc_sp v)) as (Fa1 & Fa2). unfold IB_SAVE, IB_NFR, IB_CSTK in *.
    destruct (bm_inp _ _ _ _ HM2 ltac:(cbn [b_i bset_w]; rewrite Hbi; reflexivity)) as [Hlen _].
    cbn [b_i bset_w] in Hlen. rewrite Hbi in Hlen. cbn [snd] in Hlen.
    pose proof HF2 as (F2 & F8 & F9 & F23 & F3 & F4).
    set (have0 := ir_have (w_r (b_w b))) in *.
    assert (Hh01 : 0 <= have0 <= 1) by lia.
    set (h0 := Z.to_nat have0).
    assert (Eh0 : Z.of_nat h0 = have0) by (apply Z2Nat.id; lia).
    set (wr0 := refill (b_w b) bs).
    set (wr := pulls h0 wr0).
    assert (L1 : 1 <= zlength bs) by (destruct bs as [|y bs']; [contradiction|]; unfold zlength; cbn [length]; lia).
    (* the rerun's state against the C's *)
    assert (Er : erase wr = erase w2).
    { rewrite E2. apply pulls_erase; [reflexivity|]. intros i Hi.
      assert (N0 : ir_next (w_r wr0) = 0) by reflexivity.
      rewrite N0, Z.add_0_l. subst wr0. rewrite refill_old by lia. reflexivity. }
    assert (Ewr_have : ir_have (w_r wr) = zlength bs).
    { subst wr. rewrite pulls_have.
      - subst wr0. rewrite refill_have by lia. fold have0. lia.
      - subst wr0. rewrite refill_have by lia. fold have0. lia. }
    assert (Ewr_next : ir_next (w_r wr) = have0) by (subst wr; rewrite pulls_next; change (ir_next (w_r wr0)) with 0; lia).
    assert (Ewr_input : ic_input (w_c wr) = ic_input (w_c wr0)) by (subst wr; rewrite pulls_input; reflexivity).
    assert (Ewr_s : w_s wr = w_s (b_w b)) by (subst wr; rewrite pulls_s; reflexivity).
    assert (Ewr_h : ir_hold (w_r wr) = ir_hold (w_r w2)) by exact (erase_hold _ _ Er).
    assert (Ewr_b : ir_bits (w_r wr) = ir_bits (w_r w2)) by exact (erase_bits _ _ Er).
    assert (Ewr_l : ir_left (w_r wr) = ir_left (w_r w2)) by exact (erase_left _ _ Er).
    assert (Ewr_p : ir_put (w_r wr) = ir_put (w_r w2)) by exact (erase_put _ _ Er).
    assert (Ewr_byte : forall j, 0 <= j < zlength bs ->
                       arr_get (ic_input (w_c wr)) (ir_next (w_r wr) + j) = arr_get (arr_of_list bs) j).
    { intros j Hj. rewrite Ewr_input, Ewr_next. subst wr0. unfold have0. apply refill_new; lia. }
    assert (Bytes : forall j, 0 <= j < zlength bs -> 0 <= arr_get (arr_of_list bs) j < 256).
    { intros j Hj. rewrite arr_get_of_list_ib by lia. apply Hbytes. exact Hj. }
    (* in() serves bs *)
    destruct bs as [|x bs']; [contradiction|].
    assert (RET : ret_ok (zw tab_R)) by (unfold tab_R, ret_ok, v_jalr, jalr_tgtZ; apply bv_eq; vm_compute; reflexivity).
    destruct (in_served_call v C RNG FP tab_R (bset_w b w2) I0 R2 M2 (x :: bs') RET HM2 F2 R2_10 R2_11 R2_1
                ltac:(cbn [b_i bset_w]; exact Hbi) ltac:(discriminate))
      as (R3 & MS3 & R3_10 & FR3).
    pose proof (fcell_in v C M2 376 _ (bv_unsigned (zw tab_R)) ltac:(lia) ltac:(lia) CL2) as CL3.
    pose proof (fcell_in v C M2 176 _ (bv_unsigned (zw tab_R)) ltac:(lia) ltac:(lia) C240) as C3.
    pose proof (fcell_in v C M2 112 _ (bv_unsigned (zw tab_R)) ltac:(lia) ltac:(lia) C112) as C3b.
    pose proof (fcell_in v C M2 328 _ (bv_unsigned (zw tab_R)) ltac:(lia) ltac:(lia) CP2) as CP3.
    pose proof (in_mframe v C M2 (bv_unsigned (zw tab_R))) as MF3.
    set (M3 := wbytes (wbytes (wbytes M2 (zw (CSP - 8)) (Z_to_le_bytes 8 (bv_unsigned (zw tab_R))))
                              (zw (CP + 12)) (Z_to_le_bytes 4 1)) (zw (NF + 32)) (Z_to_le_bytes 8 INP)) in *.
    pose proof (ibmem_pull v (bset_w b w2) I0 M2 (x :: bs') (bv_unsigned (zw tab_R)) C HM2 Hz2
                  ltac:(cbn [b_i bset_w]; exact Hbi) ltac:(discriminate)) as HMp.
    fold M3 in HMp. cbn [b_w bset_w b_o] in HMp.
    assert (HMr : IBMEM v (mkB wr (true, x :: bs') (b_o b)) (INP - have0) M3).
    { pose proof (ibmem_tr v (mkB (refill w2 (x :: bs')) (true, x :: bs') (b_o b)) INP (INP - have0) M3 wr
                    HMp) as P. cbn [b_w bset_w b_i b_o] in P. apply P.
      - rewrite Er. symmetry. apply erase_refill.
      - rewrite Ewr_have, refill_have, Hz2 by lia. lia.
      - rewrite Ewr_next, refill_next. lia.
      - intros j Hj. rewrite refill_have, Hz2 in Hj by lia. rewrite Ewr_byte by lia. rewrite refill_next.
        rewrite <- (Z.add_0_l j) at 2. rewrite <- Hz2 at 1. rewrite refill_new by lia. reflexivity. }
    clear HMp.
    (* BOTH (b3): the return leg reloads a7 from frame 472 *)
    pose proof (bm_fr _ _ _ _ HMr) as Hfr3.
    assert (C472 : cell s6a_segs M3 (FA + 472) 8 (NF + 32)) by tb_fs.
    (* the byte after in() *)
    pose proof (bm_in _ _ _ _ HMr) as Minr. pose proof (bm_next _ _ _ _ HMr) as Mnxr. cbn [b_w] in Minr, Mnxr.
    rewrite Ewr_have in Minr.
    pose proof (Minr 0 ltac:(lia)) as Cby. cbv beta in Cby. rewrite Z.mul_0_r in Cby.
    rewrite (Z.add_0_r (INP - have0 + ir_next (w_r wr))), (Z.add_0_r (ir_next (w_r wr))) in Cby.
    assert (Hby : 0 <= arr_get (ic_input (w_c wr)) (ir_next (w_r wr)) < 256).
    { rewrite <- (Z.add_0_r (ir_next (w_r wr))), Ewr_byte by lia. apply Bytes. lia. }
    assert (Enx : INP - have0 + ir_next (w_r wr) = INP) by (rewrite Ewr_next; lia).
    rewrite Enx in Cby, Mnxr.
    (* the rerun's NEEDBITS(14): the first have0 trips are the pulls the C already did *)
    assert (HNch : NEEDBITS_k 8 14 wr0 = NEEDBITS_k (7 - h0) 14 (pull1 wr)).
    { replace 8%nat with (h0 + (8 - h0))%nat by lia.
      rewrite (needbits_k_pulls h0 (8 - h0) 14 wr0).
      - fold wr. replace (8 - h0)%nat with (Datatypes.S (7 - h0)) by lia.
        apply needbits_k_pull; [rewrite Ewr_b; lia | rewrite Ewr_have; lia].
      - intros i Hi.
        assert (Bw : ir_bits (w_r wr0) = ir_bits (w_r (b_w b))) by reflexivity.
        assert (Hw : ir_have (w_r wr0) = have0 + zlength (x :: bs'))
          by (subst wr0; rewrite refill_have by lia; reflexivity).
        rewrite pulls_bits, pulls_have; rewrite ?Bw, ?Hw; lia. }
    assert (Bin : forall j, 0 <= j < ir_have (w_r wr) -> 0 <= arr_get (ic_input (w_c wr)) (ir_next (w_r wr) + j) < 256).
    { intros j Hj. rewrite Ewr_have in Hj. rewrite Ewr_byte by lia. apply Bytes. lia. }
    pose proof (ibmem_pull1 v C (mkB wr (true, x :: bs') (b_o b)) (INP - have0) M3 HMr
                  ltac:(cbn [b_w]; rewrite Ewr_have; lia)) as HM4. cbn [b_w] in HM4. rewrite Enx in HM4.
    destruct (pull1_vals wr ltac:(rewrite Ewr_b; lia) ltac:(rewrite Ewr_h, Ewr_b; exact Hh2) Hby
                ltac:(rewrite Ewr_have; lia)) as (Ph & Pb & Pv & Ph2).
    assert (Pin : forall j, 0 <= j < ir_have (w_r (pull1 wr)) ->
                  0 <= arr_get (ic_input (w_c (pull1 wr))) (ir_next (w_r (pull1 wr)) + j) < 256).
    { intros j Hj. rewrite Pv in Hj. unfold pull1. cbn [w_c w_r wset_r ir_next].
      replace (ir_next (w_r wr) + 1 + j) with (ir_next (w_r wr) + (1 + j)) by lia.
      apply Bin. lia. }
    assert (Mo : is_mode (w_s (pull1 wr)) = TABLE) by (cbn [pull1 w_s wset_r]; rewrite Ewr_s; exact Hm).
    assert (Pl : ir_left (w_r (pull1 wr)) = ir_left (w_r w2)) by (cbn [pull1 w_r wset_r ir_left]; exact Ewr_l).
    assert (Pp : ir_put (w_r (pull1 wr)) = ir_put (w_r w2)) by (cbn [pull1 w_r wset_r ir_put]; exact Ewr_p).
    assert (MF4 : ib_mframe v M3 (wbytes M3 (zw (NF + 32)) (Z_to_le_bytes 8 (INP + 1)))) by mfr 1.
    pose proof (fcell_nx v C M3 376 _ (INP + 1) ltac:(lia) ltac:(lia) CL3) as CL4.
    pose proof (fcell_nx v C M3 176 _ (INP + 1) ltac:(lia) ltac:(lia) C3) as C4.
    pose proof (fcell_nx v C M3 112 _ (INP + 1) ltac:(lia) ltac:(lia) C3b) as C4b.
    pose proof (fcell_nx v C M3 328 _ (INP + 1) ltac:(lia) ltac:(lia) CP3) as CP4.
    set (M4 := wbytes M3 (zw (NF + 32)) (Z_to_le_bytes 8 (INP + 1))) in *.
    rewrite tab_am_split. unfold NEEDBITS. fold wr0. rewrite HNch.
    set (bx := mkB wr (true, x :: bs') (b_o b)) in *.
    (* the counts from tab_E on the rerun's state after NEEDBITS(14), mapped to the rerun's outcome *)
    assert (T14 : forall (w3 : iw) (R5 : bvmap 5 word) (M5 : word -> option byte),
              mstepsF s6a_segs RNG (mkst R2 (zw AddrAU.f_ib_in) M2 s6a_rom) (mkst R5 (zw tab_E) M5 s6a_rom) ->
              ib_mframe v M2 M5 -> IBMEM v (bset_w bx w3) (INP - have0) M5 -> IBFIX v R5 -> IBVARS3 w3 R5 ->
              getr R5 17 = zw (NF + 32) -> getr R5 28 = zw 2 -> getr R5 19 = zw (Z.shiftr (S + 120) 3) ->
              cell s6a_segs M5 (FA + 376) 8 (ir_left (w_r w3)) -> cell s6a_segs M5 (FA + 176) 8 (Z.shiftr (S + 108) 3) ->
              cell s6a_segs M5 (FA + 112) 8 (Z.shiftr (S + 136) 3) ->
              cell s6a_segs M5 (FA + 328) 8 (bc_W v + ir_put (w_r w3)) ->
              0 <= ir_left (w_r w3) < 2 ^ 63 ->
              14 <= ir_bits (w_r w3) < 64 -> 0 <= ir_hold (w_r w3) < 2 ^ ir_bits (w_r w3) ->
              (forall j, 0 <= j < ir_have (w_r w3) -> 0 <= arr_get (ic_input (w_c w3)) (ir_next (w_r w3) + j) < 256) ->
              is_mode (w_s w3) = TABLE ->
              match tab_chk (tab_hw w3) with
              | ARun true w1 => exists R1 M1 I1, mstepsF s6a_segs RNG (mkst R2 (zw AddrAU.f_ib_in) M2 s6a_rom)
                                                                 (mkst R1 (zw tab_L) M1 s6a_rom)
                  /\ ib_mframeS v SCR M2 M1 /\ clr v HP (mkB w1 (true, x :: bs') (b_o b)) I1 R1 M1
              | ARun false w1 => exists R1 M1 I1, mstepsF s6a_segs RNG (mkst R2 (zw AddrAU.f_ib_in) M2 s6a_rom)
                                                                  (mkst R1 (zw pcb_disp) M1 s6a_rom)
                  /\ ib_mframeS v SCR M2 M1 /\ IBMEM v (mkB w1 (true, x :: bs') (b_o b)) I1 M1 /\ HP M1 /\ IBHEAD v w1 R1
                  /\ IBVARS v w1 R1 /\ cell s6a_segs M1 (FA + 376) 8 (ir_left (w_r w1))
              | ALeave w1 => exists R1 M1 I1 ra, mstepsF s6a_segs RNG (mkst R2 (zw AddrAU.f_ib_in) M2 s6a_rom)
                                                                 (mkst R1 (zw AddrAU.f_ib_in) M1 s6a_rom)
                  /\ ib_mframe v M2 M1 /\ inc (mkB w1 (true, x :: bs') (b_o b)) I1 R1 M1 ra /\ HP M1
              | ARet _ _ => False
              end).
    { intros w3 R5 M5 MS5 MF5 HM5 HF5 HV5 G17 G28 G19 C392 C240' C112' CP5 Hlf5 Hb5 Hh5 Hin5 Hm5.
      pose proof (tab_after v C RNG FP HP HP_mf ITC (bset_w bx w3) (INP - have0) R5 M5 HM5 (HP_mf M2 M5 HP2 MF5) HF5
                    ltac:(rewrite b_w_bset; exact HV5) G17 G28 G19
                    ltac:(rewrite b_w_bset; exact C392) C240' C112' ltac:(rewrite b_w_bset; exact CP5)
                    ltac:(rewrite b_w_bset; exact Hlf5)
                    ltac:(rewrite b_w_bset; exact Hb5) ltac:(rewrite b_w_bset; exact Hh5)
                    ltac:(rewrite b_w_bset; exact Hin5) ltac:(rewrite b_w_bset; exact Hm5)) as P.
      rewrite b_w_bset in P.
      destruct (tab_chk (tab_hw w3)) as [[|] w1 | w1 | rc w1]; [| | | exact P].
      - destruct P as (R1 & M1 & MS1 & MF1 & CL). exists R1, M1, (INP - have0).
        split; [exact (mstepsF_trans s6a_segs RNG _ _ _ MS5 MS1)|].
        split; [exact (ib_mframeS_trans_l v SCR _ _ _ MF5 MF1)|]. exact CL.
      - destruct P as (R1 & M1 & MS1 & MF1 & HMb & HPb & HHb & HVb & HCb). exists R1, M1, (INP - have0).
        split; [exact (mstepsF_trans s6a_segs RNG _ _ _ MS5 MS1)|].
        split; [exact (ib_mframeS_trans_l v SCR _ _ _ MF5 MF1)|]. split; [exact HMb|]. split; [exact HPb|].
        split; [exact HHb|]. split; [exact HVb | exact HCb].
      - destruct P as (R1 & M1 & MS1 & MF1 & HL & HPb). exists R1, M1, (INP - have0), tab_OR.
        split; [exact (mstepsF_trans s6a_segs RNG _ _ _ MS5 MS1)|].
        split; [exact (ib_mframe_trans v _ _ _ MF5 MF1)|]. split; [exact (oll_inc _ _ _ _ HL) | exact HPb]. }
    (* the PULLBYTE from in()'s buffer *)
    assert (L0 : 0 < bc_INN v) by lia.
    pose proof (ptw_iv INP (bc_INN v) NF 64 L0 ltac:(lia) (fun y Hy => proj2 (proj2 (bx_d_sI v C y Hy)))) as DIN.
    assert (TI : INP + bc_INN v <= 2 ^ 47) by (clear - Am_I L0 CI1; unfold amem_rng, SHB, HIGHMEM_LO in Am_I; lia).
    pose proof (bm_sh _ _ _ _ HMr) as (_ & _ & _ & _ & _ & _ & ZI & _).
    assert (WN3 : forall y : word, NF + 32 <= bv_unsigned y < NF + 40 -> M3 y <> None)
      by (intros y Hy; apply (bm_map_N _ _ _ _ HMr); unfold IB_NFR; lia).
    assert (HF4p : forall R4, (forall q, reg_in q [10; 11; 12; 17; 21; 24; 25; 28]%bv = false -> getr R4 q = getr R3 q) ->
                   IBFIX v R4).
    { intros R4 FR4. unfold IBFIX. keepr. exact HF2. }
    destruct (Z_le_gt_dec (ir_bits (w_r w2)) 5) as [B5|B6].
    - (* back to NEEDBITS(14)'s head *)
      destruct (tab_ret_h M3 R3 NF INP (ir_hold (w_r wr)) (ir_bits (w_r wr))
                  (arr_get (ic_input (w_c wr)) (ir_next (w_r wr))) INP (bc_INN v)
                  ltac:(keepr; exact F23)
                  ltac:(keepr; rewrite Ewr_h; exact R2_26) ltac:(keepr; rewrite Ewr_b; exact R2_18)
                  ltac:(lia) ltac:(rewrite Ewr_h, Ewr_b; exact Hh2) ltac:(rewrite Ewr_b; lia) Hby
                  ltac:(lia) L0 TI ltac:(lia) ltac:(lia) Am_I Am_N ltac:(lia) (ZI L0) Mnxr Cby WN3 RNG FpN (fp_inp v RNG FP L0) (fp_shINP v RNG FP L0)
                  FA (zlength (x :: bs')) ltac:(keepr; exact F9) ltac:(keepr; rewrite Ewr_b; exact R2_19) R3_10
                  ltac:(lia) C472 FpF ltac:(lia) ltac:(rewrite Ewr_b; lia))
        as (R4 & MS4 & R4_26 & R4_18 & R4_10 & R4_21 & R4_17 & R4_28 & FR4).
      fold M4 in MS4.
      assert (HF4 : IBFIX v R4) by exact (HF4p R4 FR4).
      assert (HV4 : IBVARS3 (pull1 wr) R4).
      { unfold IBVARS3. rewrite Ph, Pb, Pv, Ewr_have.
        split; [exact R4_26|]. split; [exact R4_18 | exact R4_21]. }
      pose proof (tab_need v C RNG FP (7 - h0) (bset_w bx (pull1 wr)) (INP - have0) R4 M4 HM4
                    HF4 HV4 ltac:(rewrite b_w_bset, Pb; exact R4_10) R4_17 R4_28
                    ltac:(rewrite b_w_bset, Pb, Ewr_b; lia) Ph2 Pin
                    ltac:(rewrite b_w_bset, Pb, Ewr_b; lia)) as P.
      rewrite b_w_bset in P.
      destruct (NEEDBITS_k (7 - h0) 14 (pull1 wr)) as [[] w3 | w3 | rc w3] eqn:EN3; [| | contradiction].
      + destruct P as (R5 & M5 & MS5 & MF5 & AG5 & HM5 & HF5 & HV5 & K5 & Hh5 & Hb5 & Hin5 & Ks5 & Kp5 & Kl5).
        rewrite bset_w_twice in HM5.
        apply (T14 w3 R5 M5); [exact (mstepsF_trans s6a_segs RNG _ _ _ MS3 (mstepsF_trans s6a_segs RNG _ _ _ MS4 MS5))
                              | exact (ib_mframe_trans v _ _ _ MF3 (ib_mframe_trans v _ _ _ MF4 MF5)) | exact HM5
                              | exact HF5 | exact HV5 | | | | | | | | | lia | exact Hh5 | exact Hin5 | rewrite Ks5; exact Mo].
        * rewrite K5 by reflexivity. exact R4_17.
        * rewrite K5 by reflexivity. exact R4_28.
        * keepr. exact R2_27.
        * rewrite Kl5, Pl. apply (fcell_ag v C M4); [lia | lia | exact AG5 | exact CL4].
        * apply (fcell_ag v C M4); [lia | lia | exact AG5 | exact C4].
        * apply (fcell_ag v C M4); [lia | lia | exact AG5 | exact C4b].
        * rewrite Kp5, Pp. apply (fcell_ag v C M4); [lia | lia | exact AG5 | exact CP4].
        * rewrite Kl5, Pl. exact Hlf.
      + destruct P as (R5 & M5 & MS5 & MF5 & AG5 & HM5 & HF5 & Hz5 & E5 & S26 & S18 & S21 & S10 & S11 & S1 & S19 & FR5
                       & Sb & Sh & Sbits).
        exists R5, M5, (INP - have0), tab_R.
        split; [exact (mstepsF_trans s6a_segs RNG _ _ _ MS3 (mstepsF_trans s6a_segs RNG _ _ _ MS4 MS5))|].
        assert (MF35 : ib_mframe v M2 M5) by exact (ib_mframe_trans v _ _ _ MF3 (ib_mframe_trans v _ _ _ MF4 MF5)).
        split; [exact MF35|].
        split; [|exact (HP_mf M2 M5 HP2 MF35)].
        unfold inc. cbn [b_w]. rewrite bset_w_twice in HM5.
        split; [exact HM5|]. split; [exact HF5|]. split; [exact Hz5|].
        split; [rewrite E5, pulls_left, Pl; apply (fcell_ag v C M4); [lia | lia | exact AG5 | exact CL4]|].
        split; [exact S10|]. split; [exact S11|]. split; [exact S1 | left; reflexivity].
    - (* the last byte: to the counts *)
      destruct (tab_ret_e M3 R3 NF INP (ir_hold (w_r wr)) (ir_bits (w_r wr))
                  (arr_get (ic_input (w_c wr)) (ir_next (w_r wr))) INP (bc_INN v)
                  ltac:(keepr; exact F23)
                  ltac:(keepr; rewrite Ewr_h; exact R2_26) ltac:(keepr; rewrite Ewr_b; exact R2_18)
                  ltac:(lia) ltac:(rewrite Ewr_h, Ewr_b; exact Hh2) ltac:(rewrite Ewr_b; lia) Hby
                  ltac:(lia) L0 TI ltac:(lia) ltac:(lia) Am_I Am_N ltac:(lia) (ZI L0) Mnxr Cby WN3 RNG FpN (fp_inp v RNG FP L0) (fp_shINP v RNG FP L0)
                  FA (zlength (x :: bs')) ltac:(keepr; exact F9) ltac:(keepr; rewrite Ewr_b; exact R2_19) R3_10
                  ltac:(lia) C472 FpF ltac:(lia) ltac:(rewrite Ewr_b; lia))
        as (R4 & MS4 & R4_26 & R4_18 & R4_21 & R4_17 & R4_28 & FR4).
      fold M4 in MS4.
      rewrite (needbits_k_done (7 - h0) 14 (pull1 wr) ltac:(rewrite Pb, Ewr_b; lia)).
      apply (T14 (pull1 wr) R4 M4); [exact (mstepsF_trans s6a_segs RNG _ _ _ MS3 MS4) | exact (ib_mframe_trans v _ _ _ MF3 MF4)
                                     | exact HM4 | exact (HF4p R4 FR4) | | exact R4_17 | exact R4_28 | | | exact C4 | exact C4b | | | | exact Ph2 | exact Pin
                                     | exact Mo].
      + unfold IBVARS3. rewrite Ph, Pb, Pv, Ewr_have.
        split; [exact R4_26|]. split; [exact R4_18 | exact R4_21].
      + keepr. exact R2_27.
      + rewrite Pl. exact CL4.
      + rewrite Pp. exact CP4.
      + rewrite Pl. exact Hlf.
      + rewrite Pb, Ewr_b. lia.
  Qed.
End ResN.
End FXG.
