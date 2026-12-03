(*            (shared C5               , rules                ):                                ,                 11-15 text                             (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* DRAFT of the both twin (b3, seat of             ): NOT BUILT, NOT REVIEWED. Made by                   from the ASan template                   (md5         ) with the patch list                             (22 patches). TABLE's header against lift back_table_am, composed over the both IbA_Tab1a / Tab3a / Tab8a / Tab14a / Tab15a / Tab16a and IbIn6aW: the both arm spills a2 and s11 to frames 112 / 176 and does not spill put (frame cell 328 of IBMEM), so the template's ibmem_spill296 is NOT in the twin; the refusal goes through the NEW lemma ib_in_null_at6 (IbIn6aW.ib_in_null_at for a return leg that also restores x6). tab_served and tab_hdr differ by the cell number 392 -> 376. The header's words are the template's and STALE. *)
(* ZIB_A, arm group TABLE (       ,           ): the ASan twin of                  TABLE's header (tab_hdr), against
   lift back_table_am: from the TABLE case's entry (pcb_arm TABLE, IBARM: s9 = (S + 108) >> 3, s11 = CP) to CODELENS'
   loop head (clr), to the dispatch (BAD), or to inf_leave when in() answers nothing (IbIn6a.ib_in_null_at). NEEDBITS(14)
   and the order loop each may call in(); when it serves, the model reruns back_table_am on the refilled input
   (IbA_Tab15a / 16a, IbA_TabM4a); a second call gets nothing (the DSL's in() serves its buffer once). *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbLib6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbRt6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbMem6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbPull6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbMono6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbIn6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbInS6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_Tab0a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_TabMa. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_TabM2a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_TabM3a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_TabM4a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_TabM5a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_Tab10a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_Tab1a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_Tab2a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_Tab3a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_Tab4a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_Tab5a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_Tab6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_Tab8a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_Tab9a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_Tab11a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_Tab12a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_TabFa. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_TabIa. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_FrSa. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_Tab13a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_Tab14a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_Tab15a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_Tab16a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require IbIn6aW.
Import ListNotations.
Local Open Scope Z_scope.
#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Strategy opaque [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Inftrees.inflate_table].

(* g-residue's IbA_Sto12a: a kept register through the keep lists *)
Local Ltac keepr :=
  repeat match goal with
  | H : forall q, @?P q -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr ?R' q = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr ?R q |- context [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr ?R' ?r] => rewrite (H r) by reflexivity
  | H : forall q, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr ?R' q = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr ?R q |- context [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr ?R' ?r] => rewrite (H r)
  end.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

Section Hdr.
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

  (** the header's end: CODELENS' loop head (clr), or as every arm ends (ib_arm_post) *)
  Definition tab_post (r : @OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.bres OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ZArmsGen.ib_inst OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ZArmsGen.ib_outst bool) (M : word -> option byte)
             (R' : bvmap 5 word) (M' : word -> option byte) (pc' : Z) : Prop :=
    match r with
    | OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.BOk _ true b1 => pc' = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_Tab6a.tab_L /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_FrSa.ib_mframeS v SCR M M' /\ exists I1, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_Tab13a.clr v HP b1 I1 R' M'
    | OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.BOk _ false _ => OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_FrSa.ib_arm_postS v SCR r M R' M' pc' /\ HP M'
    | OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.BOut _ _ => OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.ib_arm_post v r M R' M' pc'
    end.

  (** BOTH (b3), NEW: IbIn6aW.ib_in_null_at for a return leg that also restores t1 = x6 (the order loop's leg,
      `mv t1,s11`: IbA_Tab3a.tab_or_fail). The statement is IbIn6aW.ib_in_null_at's with the leg's kept list
      [6; 17; 24; 28] in the place of [17; 24; 28]; the proof is its proof (no register of the post is x6) *)
  Lemma ib_in_null_at6 : forall (ra : Z) (bx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.ibst) (w : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iw) (I : Z) (R : bvmap 5 word) (M : word -> option byte),
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Hoare.ret_ok (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ra) ->
    (forall (M0 : word -> option byte) (R0 : bvmap 5 word), OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R0 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw 0 ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R0 9 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw FA -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M0 (FA + 472) 8 (NF + 32) ->
       exists R0', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R0 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ra) M0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R0' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbIn6aW.pcb_innull) M0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
                   /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R0' 17 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (NF + 32)
                   /\ (forall q, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in q [6; 17; 24; 28]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R0' q = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R0 q)) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.IBMEM v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.bset_w bx w) I M -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.IBFIX v R -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_have (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r w) = 0 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (FA + 376) 8 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_left (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r w)) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw CP -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 11 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (NF + 32) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 1 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ra ->
    snd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ZArmsGen.ib_in (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_i bx)) = [] -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zlength (snd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_i bx)) < 2 ^ 31 ->
    exists R' M', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_ib_in) M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.pcb_leave) M' OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.ib_mframe v M M'
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.IBMEM v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.mkB (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.set_ret (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.null_in w) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.Z_BUF_ERROR) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_i bx) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_o bx)) 0 M' /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.IBFIX v R'
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.IBVARSL v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.set_ret (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.null_in w) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.Z_BUF_ERROR) R'
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M' (FA + 376) 8 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_left (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.set_ret (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.null_in w) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.Z_BUF_ERROR)))
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_ret (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.set_ret (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.null_in w) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.Z_BUF_ERROR)))
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 18 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (if OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_ret (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.set_ret (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.null_in w) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.Z_BUF_ERROR)) =? OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.Z_STREAM_END then OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.Z_BUF_ERROR
                          else OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_ret (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.set_ret (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.null_in w) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.Z_BUF_ERROR))).
  Proof using C FP.
    intros ra bx w I R M RET RF HM HF Hh0 CL G10 G11 G1 Hn Hz.
    pose proof (bx_NF v C) as (CNF1 & CNF2 & CNF3). pose proof (bx_CSP v C) as (CC'1 & CC'2 & CC'3).
    pose proof (bx_sp v C) as (Csp1 & Csp2 & Csp3 & Csp4).
    pose proof (fa_of_bounds (bc_sp v)) as (Fa1 & Fa2).
    pose proof HF as (F2 & F8 & F9 & F23 & F3 & F4).
    pose proof (bm_fr _ _ _ _ HM) as (_ & Fsl).
    assert (C472 : cell s6a_segs M (FA + 472) 8 (NF + 32)).
    { apply Fsl. unfold ib_fslots. cbn [In]. repeat (first [left; reflexivity | right]). }
    destruct (IbIn6aW.in_null_call v C RNG FP ra bx w I R M RET HM F2 G10 G11 G1 Hn Hz) as (R2 & MS2 & R2_10 & FR2).
    set (M1 := wbytes M (zw (bc_CSP v - 8)) (Z_to_le_bytes 8 (bv_unsigned (zw ra)))) in *.
    pose proof (bx_d_fC v C) as DfC. pose proof (bx_d_fN v C) as DfN.
    unfold IB_CSTK, IB_NFR, IB_SAVE in *.
    assert (C472' : cell s6a_segs M1 (FA + 472) 8 (NF + 32)).
    { subst M1. apply cell_write_other; [exact C472 | ..];
        rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ]; lia. }
    destruct (RF M1 R2 R2_10 ltac:(rewrite FR2 by reflexivity; exact F9) C472') as (R3 & MS3 & R3_17 & FR3).
    destruct (IbIn6aW.in_fail_run RNG M1 R3 (NF + 32) R3_17 ltac:(lia)
                ltac:(intros x Hx; apply wbytes_grows, (bm_map_N _ _ _ _ HM); unfold IB_NFR; lia)
                (fp_nfslot v RNG FP))
      as (R4 & MS4 & R4_24 & R4_18 & R4_10 & FR4).
    set (M' := wbytes M1 (zw (NF + 32)) (Z_to_le_bytes 8 0)).
    exists R4, M'.
    split; [exact (mstepsF_trans s6a_segs RNG _ _ _ MS2 (mstepsF_trans s6a_segs RNG _ _ _ MS3 MS4))|].
    split.
    { split; [intros x Hx; apply wbytes_grows, wbytes_grows, Hx|].
      intros x X1 X2 X3 X4 X5 X6 X7 X8. subst M' M1.
      rewrite !wbytes_inside; rewrite ?length_Z_to_le_bytes; try reflexivity; unfold IB_CSTK in *; lia. }
    split.
    { subst M'. pose proof (ibmem_cslot v _ I M (bc_CSP v - 8) (Z_to_le_bytes 8 (bv_unsigned (zw ra))) C HM
                              ltac:(unfold IB_CSTK; lia) ltac:(rewrite length_Z_to_le_bytes; cbn; lia)) as HM1.
      exact (ibmem_null v (bset_w bx w) I M1 Z_BUF_ERROR C HM1). }
    split.
    { unfold IBFIX. rewrite !FR4, !FR3, !FR2 by reflexivity. repeat split; assumption. }
    split.
    { unfold IBVARSL. cbn [set_ret null_in w_r wset_r wset_c irset_ret irset_have irset_next ir_have].
      split; [exact R4_24 | rewrite (FR4 17%bv) by reflexivity; exact R3_17]. }
    split.
    { subst M' M1. cbn [set_ret null_in w_r wset_r wset_c irset_ret irset_have irset_next ir_left].
      apply cell_write_other; [apply cell_write_other; [exact CL | ..] | ..];
        rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ]; lia. }
    cbn [set_ret null_in w_r wset_r wset_c irset_ret irset_have irset_next ir_ret]. unfold Z_BUF_ERROR, Z_STREAM_END.
    split; [exact R4_10 | exact R4_18].
  Qed.

  (** in() answers nothing at either of TABLE's calls: inf_leave with Z_BUF_ERROR *)
  Lemma tab_in_null : forall (A : Type) (bx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.ibst) (I : Z) (R : bvmap 5 word) (M : word -> option byte) (ra : Z),
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_Tab16a.inc v bx I R M ra -> snd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ZArmsGen.ib_in (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_i bx)) = [] -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zlength (snd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_i bx)) < 2 ^ 31 ->
    exists R' M', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_ib_in) M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.pcb_leave) M' OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.ib_arm_post v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.BOut A (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.mkB (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.set_ret (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.null_in (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w bx)) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.Z_BUF_ERROR) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_i bx) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_o bx))) M R' M' OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.pcb_leave.
  Proof using C FP.
    fp_ctx v C RNG FP.
    intros A bx I R M ra (HM & HF & H0 & CL & G10 & G11 & G1 & Hra) Hn Hz.
    assert (RET : ret_ok (zw ra)).
    { destruct Hra as [-> | ->]; [unfold tab_R | unfold tab_OR]; unfold ret_ok, v_jalr, jalr_tgtZ;
        apply bv_eq; vm_compute; reflexivity. }
    pose proof (bx_sp v C) as (Csp1 & Csp2 & Csp3 & Csp4). pose proof (bx_NF v C) as (CNF1 & CNF2 & CNF3).
    pose proof (bx_am v C) as (Am_C & Am_F & Am_N & _).
    pose proof (fa_of_bounds (bc_sp v)) as (Fa1 & Fa2). unfold IB_SAVE, IB_NFR in *.
    (* BOTH (b3): the two return legs reload a7 from frame 472; the order loop's also restores t1 from s11 *)
    assert (RF : forall (M0 : word -> option byte) (R0 : bvmap 5 word), getr R0 10 = zw 0 ->
               getr R0 9 = zw FA -> cell s6a_segs M0 (FA + 472) 8 (NF + 32) ->
               exists R0', mstepsF s6a_segs RNG (mkst R0 (zw ra) M0 s6a_rom) (mkst R0' (zw IbIn6aW.pcb_innull) M0 s6a_rom)
                           /\ getr R0' 17 = zw (NF + 32)
                           /\ (forall q, reg_in q [6; 17; 24; 28]%bv = false -> getr R0' q = getr R0 q)).
    { intros M0 R0 H0' H9' C472'. destruct Hra as [-> | ->].
      - destruct (tab_ret_fail RNG M0 R0 FA NF H9' H0' ltac:(lia) ltac:(lia) C472' FpF)
          as (R0' & MS0 & _ & R17 & _ & Fr0).
        exists R0'. split; [exact MS0|]. split; [exact R17|].
        intros q Hq. apply Fr0. cbn [reg_in] in Hq. apply Bool.orb_false_iff in Hq. exact (proj2 Hq).
      - destruct (tab_or_fail RNG M0 R0 FA NF (bv_unsigned (getr R0 27)) H9' H0' (eq_sym (zw_u (getr R0 27)))
                    ltac:(lia) ltac:(lia) (u64_range (getr R0 27)) C472' FpF)
          as (R0' & MS0 & _ & R17 & _ & Fr0).
        exists R0'. split; [exact MS0|]. split; [exact R17 | exact Fr0]. }
    assert (HMw : IBMEM v (bset_w bx (b_w bx)) I M) by (rewrite bset_w_self; exact HM).
    destruct (ib_in_null_at6 ra bx (b_w bx) I R M RET RF HMw HF H0 CL G10 G11 G1 Hn Hz)
      as (R' & M' & MS & MF & HM' & HF' & HV' & C400' & R'22 & R'19).
    exists R', M'. split; [exact MS|]. unfold ib_arm_post. split; [exact MF|].
    split; [reflexivity|].
    split; [exists 0, (ir_put (w_r (b_w (mkB (set_ret (null_in (b_w bx)) Z_BUF_ERROR) (b_i bx) (b_o bx)))));
            rewrite bput_id; exact HM'|].
    split; [exact HF'|]. split; [exact HV'|]. split; [exact C400'|]. split; [exact R'22 | exact R'19].
  Qed.

  (** in() served: the rerun's ends, as the header's *)
  Lemma tab_served : forall (b : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.ibst) (bs : list Z) (wf : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iw) (R2 : bvmap 5 word) (M0 M2 : word -> option byte),
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.back_table_am (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b) = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ALeave wf -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_i b = (false, bs) -> bs <> [] -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zlength bs < 2 ^ 31 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.ib_mframe v M0 M2 ->
    match OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.back_table_am (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.refill (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b) bs) with
    | OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ARun true w1 => exists R1 M1 I1, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_ib_in) M2 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_Tab6a.tab_L) M1 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
        /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_FrSa.ib_mframeS v SCR M2 M1 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_Tab13a.clr v HP (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.mkB w1 (true, bs) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_o b)) I1 R1 M1
    | OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ARun false w1 => exists R1 M1 I1, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_ib_in) M2 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
                                                         (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.pcb_disp) M1 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
        /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_FrSa.ib_mframeS v SCR M2 M1 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.IBMEM v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.mkB w1 (true, bs) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_o b)) I1 M1 /\ HP M1 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.IBHEAD v w1 R1 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.IBVARS v w1 R1
        /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M1 (FA + 376) 8 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_left (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r w1))
    | OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ALeave w1 => exists R1 M1 I1 ra, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_ib_in) M2 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
                                                        (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_ib_in) M1 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
        /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.ib_mframe v M2 M1 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_Tab16a.inc v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.mkB w1 (true, bs) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_o b)) I1 R1 M1 ra /\ HP M1
    | OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ARet _ _ => False
    end ->
    exists R' M' pc', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_ib_in) M2 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw pc') M' OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
      /\ tab_post (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.lift OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ZArmsGen.ib_in OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.back_table_am b) M0 R' M' pc'.
  Proof using C FP.
    fp_ctx v C RNG FP.
    intros b bs wf R2 M0 M2 HL Hbi Hne Hz MF0 P.
    destruct (back_table_am (refill (b_w b) bs)) as [[|] w1 | w1 | rc w1] eqn:E2; [| | | destruct P].
    - destruct P as (R1 & M1 & I1 & MS & MF & CL).
      rewrite (lift_refill back_table_am b bs wf true w1 HL Hbi Hne E2).
      exists R1, M1, tab_L. split; [exact MS|]. unfold tab_post; cbv beta iota.
      split; [reflexivity|]. split; [exact (ib_mframeS_trans_l v SCR _ _ _ MF0 MF)|]. exists I1. exact CL.
    - destruct P as (R1 & M1 & I1 & MS & MF & HM1 & HP1 & HH1 & HV1 & HC1).
      rewrite (lift_refill back_table_am b bs wf false w1 HL Hbi Hne E2).
      exists R1, M1, pcb_disp. split; [exact MS|]. unfold tab_post, ib_arm_postS; cbv beta iota.
      split; [split; [exact (ib_mframeS_trans_l v SCR _ _ _ MF0 MF)|]; split; [reflexivity|];
              split; [exists I1; exact HM1|]; split; [exact HH1|]; split; [exact HV1 | exact HC1] | exact HP1].
    - destruct P as (R1 & M1 & I1 & ra & MS & MF & HI & HP1).
      rewrite (lift_refill_null back_table_am b bs wf w1 HL Hbi Hne E2).
      destruct (tab_in_null bool (mkB w1 (true, bs) (b_o b)) I1 R1 M1 ra HI eq_refl Hz) as (R' & M' & MS' & POST).
      exists R', M', pcb_leave. split; [exact (mstepsF_trans s6a_segs RNG _ _ _ MS MS')|].
      unfold tab_post; cbv beta iota. unfold ib_arm_post in POST |- *. destruct POST as (MF' & POST).
      split; [exact (ib_mframe_trans v _ _ _ MF0 (ib_mframe_trans v _ _ _ MF MF')) | exact POST].
  Qed.

  (** in() was called: it serves (false, x :: bs') or it answers nothing *)
  Lemma tab_in_cases : forall (b : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.ibst), snd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ZArmsGen.ib_in (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_i b)) <> [] ->
    exists x bs', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_i b = (false, x :: bs').
  Proof using.
    intros b Hn. revert Hn. destruct (b_i b) as [[|] [|x bs']] eqn:Ebi; intros Hn;
      try (exfalso; apply Hn; reflexivity).
    exists x, bs'. reflexivity.
  Qed.

  (** ** TABLE's header. BOTH (b3): the arm spills a2 = (S + 136) >> 3 to frame 112 and s11 = (S + 108) >> 3 to
      frame 176 (IbA_Tab1a.tab_spill); put is not spilled (frame cell 328, IBMEM's bm_put), so the template's
      ibmem_spill296 has no both form and is not here: IBMEM across the two spills is IbA_TabFa.ibmem_ftmp *)
  Lemma tab_hdr : forall (b : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.ibst) (I0 : Z) (R : bvmap 5 word) (M : word -> option byte),
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.IBMEM v b I0 M -> HP M -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.IBARM v R -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.IBVARS v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b) R ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (FA + 376) 8 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_left (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b))) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_mode (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_s (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b)) = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.TABLE ->
    0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_bits (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b)) < 64 -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_hold (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b)) < 2 ^ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_bits (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b)) ->
    0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_have (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b)) < 2 ^ 31 -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_left (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b)) < 2 ^ 63 ->
    (forall j, 0 <= j < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_have (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b)) ->
               0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ic_input (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_c (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b))) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_next (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b)) + j) < 256) ->
    (forall j, 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_of_list (snd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_i b))) j < 256) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zlength (snd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_i b)) < 2 ^ 31 ->
    exists R' M' pc', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.pcb_arm OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.TABLE)) M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw pc') M' OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
      /\ tab_post (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.lift OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ZArmsGen.ib_in OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.back_table_am b) M R' M' pc'.
  Proof using C FP HP_mf ITC.
    fp_ctx v C RNG FP.
    intros b I0 R M HM HPM HA HV CL Hm Hb Hh Hhv Hlf Hin A10 A11.
    pose proof (bx_sp v C) as (Csp1 & Csp2 & Csp3 & Csp4). pose proof (bx_CP v C) as (CC1 & CC2 & CC3).
    pose proof (bx_S v C) as (CS1 & CS2 & CS3). pose proof (bx_W v C) as (CW1 & CW2 & CW3).
    pose proof (bx_am v C) as (Am_C & Am_F & Am_N & Am_Z & Am_S & _).
    pose proof (fa_of_bounds (bc_sp v)) as (Fa1 & Fa2). unfold IB_SAVE in *.
    assert (S47 : S + 7176 <= 2 ^ 47) by (clear - Am_S; unfold amem_rng, SHB, HIGHMEM_LO in Am_S; lia).
    destruct HA as (HF & A27 & A19 & A12 & Aret & Atw & A17 & A28).
    pose proof HF as (F2 & F8 & F9 & F23 & F3 & F4). pose proof HV as (V27 & V18 & V21).
    pose proof (bm_arrs _ _ _ _ HM) as (Ll & _). pose proof (bm_fr _ _ _ _ HM) as Hfr.
    assert (WF1 : forall x : word, FA + 112 <= bv_unsigned x < FA + 120 -> M x <> None)
      by (intros y Hy; apply (bm_map_f _ _ _ _ HM); lia).
    assert (WF2 : forall x : word, FA + 176 <= bv_unsigned x < FA + 184 -> M x <> None)
      by (intros y Hy; apply (bm_map_f _ _ _ _ HM); lia).
    assert (HS9 : 0 <= Z.shiftr (S + 108) 3 < 2 ^ 64).
    { rewrite Z.shiftr_div_pow2 by lia. split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]. }
    assert (Hbytes : forall bs, b_i b = (false, bs) -> forall j, 0 <= j < zlength bs -> 0 <= nth (Z.to_nat j) bs 0 < 256).
    { intros bs Ebi j Hj. rewrite <- arr_get_of_list_ib by exact Hj. pose proof (A10 j) as P. rewrite Ebi in P. exact P. }
    (* BOTH (b3): the arm's two spills, a2 = (S + 136) >> 3 to frame 112 and s11 = (S + 108) >> 3 to frame 176,
       common to both entries; put stays in its frame cell 328 (IBMEM's bm_put) *)
    set (M1 := tab_spill M FA (Z.shiftr (S + 108) 3) (Z.shiftr (S + 136) 3)).
    assert (HM1 : IBMEM v b I0 M1).
    { pose proof (ibmem_ftmp v C b I0 M 112 (Z_to_le_bytes 8 (Z.shiftr (S + 136) 3)) HM ltac:(lia) ltac:(tb_len)
                    ltac:(left; tb_len) ltac:(tb_nfs)) as H1.
      exact (ibmem_ftmp v C b I0 (wbytes M (zw (FA + 112)) (Z_to_le_bytes 8 (Z.shiftr (S + 136) 3))) 176
               (Z_to_le_bytes 8 (Z.shiftr (S + 108) 3)) H1 ltac:(lia) ltac:(tb_len) ltac:(left; tb_len)
               ltac:(tb_nfs)). }
    assert (MF1 : ib_mframe v M M1).
    { unfold M1, tab_spill.
      apply (ib_mframe_trans v _ (wbytes M (zw (FA + 112)) (Z_to_le_bytes 8 (Z.shiftr (S + 136) 3))) _);
        (apply IbA_Sto6a.ib_mframe_w; rewrite ?length_Z_to_le_bytes; [lia | lia | intros ? ?; left; lia]). }
    assert (CL1 : cell s6a_segs M1 (FA + 376) 8 (ir_left (w_r (b_w b))))
      by (unfold M1, tab_spill; apply cell_write_other; [apply cell_write_other; [exact CL | ..] | ..]; tb_len).
    assert (C2401 : cell s6a_segs M1 (FA + 176) 8 (Z.shiftr (S + 108) 3))
      by (unfold M1, tab_spill; apply cell_write_same; tb_zl).
    assert (C1121 : cell s6a_segs M1 (FA + 112) 8 (Z.shiftr (S + 136) 3))
      by (unfold M1, tab_spill; apply cell_write_other; [apply cell_write_same; tb_zl | ..]; tb_len).
    assert (CP1 : cell s6a_segs M1 (FA + 328) 8 (bc_W v + ir_put (w_r (b_w b)))) by exact (bm_put _ _ _ _ HM1).
    (* NEEDBITS(14) done: the counts on (tab_after), and in() in the order loop *)
    assert (AFTER : forall (w3 : iw) (R3 : bvmap 5 word) (M3 : word -> option byte),
              NEEDBITS 14 (b_w b) = ARun tt w3 ->
              mstepsF s6a_segs RNG (mkst R (zw (pcb_arm TABLE)) M s6a_rom) (mkst R3 (zw tab_E) M3 s6a_rom) ->
              ib_mframe v M M3 -> IBMEM v (bset_w b w3) I0 M3 -> IBFIX v R3 -> IBVARS3 w3 R3 ->
              getr R3 17 = zw (NF + 32) -> getr R3 28 = zw 2 -> getr R3 19 = zw (Z.shiftr (S + 120) 3) ->
              cell s6a_segs M3 (FA + 376) 8 (ir_left (w_r w3)) -> cell s6a_segs M3 (FA + 176) 8 (Z.shiftr (S + 108) 3) ->
              cell s6a_segs M3 (FA + 112) 8 (Z.shiftr (S + 136) 3) ->
              cell s6a_segs M3 (FA + 328) 8 (bc_W v + ir_put (w_r w3)) ->
              14 <= ir_bits (w_r w3) < 64 -> 0 <= ir_hold (w_r w3) < 2 ^ ir_bits (w_r w3) ->
              (forall j, 0 <= j < ir_have (w_r w3) -> 0 <= arr_get (ic_input (w_c w3)) (ir_next (w_r w3) + j) < 256) ->
              w_s w3 = w_s (b_w b) -> ir_left (w_r w3) = ir_left (w_r (b_w b)) ->
              exists R' M' pc', mstepsF s6a_segs RNG (mkst R (zw (pcb_arm TABLE)) M s6a_rom) (mkst R' (zw pc') M' s6a_rom)
                /\ tab_post (lift ZArmsGen.ib_in back_table_am b) M R' M' pc').
    { intros w3 R3 M3 HN MS3 MF3 HM3 HF3 HV3 G17 G28 G19 C392 C240 C112 CP3 Hb3 Hh3 Hin3 Es3 El3.
      pose proof (tab_after v C RNG FP HP HP_mf ITC (bset_w b w3) I0 R3 M3 HM3 (HP_mf M M3 HPM MF3) HF3
                    ltac:(rewrite b_w_bset; exact HV3) G17 G28 G19
                    ltac:(rewrite b_w_bset; exact C392) C240 C112 ltac:(rewrite b_w_bset; exact CP3)
                    ltac:(rewrite b_w_bset, El3; exact Hlf)
                    ltac:(rewrite b_w_bset; exact Hb3) ltac:(rewrite b_w_bset; exact Hh3)
                    ltac:(rewrite b_w_bset; exact Hin3) ltac:(rewrite b_w_bset, Es3; exact Hm)) as P.
      rewrite b_w_bset in P.
      pose proof (tab_am_after (b_w b) w3 HN) as EA.
      destruct (tab_chk (tab_hw w3)) as [[|] w1 | wl | rc w1] eqn:E1; [| | | contradiction].
      - (* CODELENS' loop head *)
        rewrite ?E1 in EA. destruct P as (R1 & M4 & MS1 & MF4 & CL4).
        rewrite (lift_run back_table_am b true w1 EA).
        exists R1, M4, tab_L. split; [exact (mstepsF_trans s6a_segs RNG _ _ _ MS3 MS1)|].
        unfold tab_post; cbv beta iota. split; [reflexivity|]. split; [exact (ib_mframeS_trans_l v SCR _ _ _ MF3 MF4)|].
        exists I0. exact CL4.
      - (* too many length or distance symbols / invalid code lengths set: BAD *)
        rewrite ?E1 in EA. destruct P as (R1 & M4 & MS1 & MF4 & HM4 & HP4 & HH4 & HV4 & HC4).
        rewrite (lift_run back_table_am b false w1 EA).
        exists R1, M4, pcb_disp. split; [exact (mstepsF_trans s6a_segs RNG _ _ _ MS3 MS1)|].
        unfold tab_post, ib_arm_postS; cbv beta iota.
        split; [split; [exact (ib_mframeS_trans_l v SCR _ _ _ MF3 MF4)|]; split; [reflexivity|];
                split; [exists I0; exact HM4|]; split; [exact HH4|]; split; [exact HV4 | exact HC4] | exact HP4].
      - (* in() from the order loop *)
        rewrite ?E1 in EA. destruct P as (R1 & M4 & MS1 & MF4 & HL & HP4).
        pose proof (oll_inc v _ _ _ _ HL) as HI.
        destruct (list_eq_dec Z.eq_dec (snd (ZArmsGen.ib_in (b_i b))) []) as [Hn|Hn].
        + rewrite (lift_null back_table_am b wl EA Hn), (ib_in_fst_nil (b_i b) Hn).
          destruct (tab_in_null bool (bset_w b wl) I0 R1 M4 tab_OR HI Hn A11) as (R' & M' & MS' & POST).
          exists R', M', pcb_leave.
          split; [exact (mstepsF_trans s6a_segs RNG _ _ _ MS3 (mstepsF_trans s6a_segs RNG _ _ _ MS1 MS'))|].
          unfold tab_post; cbv beta iota. unfold ib_arm_post in POST |- *. destruct POST as (MF' & POST).
          split; [exact (ib_mframe_trans v _ _ _ MF3 (ib_mframe_trans v _ _ _ MF4 MF')) | exact POST].
        + destruct (tab_in_cases b Hn) as (x & bs' & Ebi).
          pose proof A11 as A11'. rewrite Ebi in A11'. cbn [snd] in A11'.
          destruct (tab_rerun_O (b_w b) w3 wl (x :: bs') HN E1 ltac:(lia) ltac:(lia)) as (k & wl' & Erer & X & Bd).
          destruct (tab_chk_leave _ _ E1) as (Ec & HL1).
          destruct (ll1_leave_keeps 19 (tab_h0 (tab_hw w3)) wl HL1
                      ltac:(unfold lens7; intros j Hj; change (is_have (w_s (tab_h0 (tab_hw w3)))) with 0 in Hj; lia)
                      ltac:(change (is_lens (w_s (tab_h0 (tab_hw w3)))) with (is_lens (w_s w3)); rewrite Es3; exact Ll)
                      ltac:(change (is_have (w_s (tab_h0 (tab_hw w3)))) with 0; lia)
                      (tab_h0hw_ncode w3) (tab_h0hw_bits w3))
            as (L7 & Ll' & _ & Em & Enl & End).
          assert (Hmwl : is_mode (w_s wl) = TABLE).
          { rewrite Em. change (is_mode (w_s (tab_h0 (tab_hw w3)))) with (is_mode (w_s w3)). rewrite Es3. exact Hm. }
          destruct (hw_vals w3 ltac:(lia) ltac:(lia)) as (Hnl0 & Hnd0 & _ & _ & _).
          apply Bool.orb_false_iff in Ec. destruct Ec as (Ec1 & Ec2). apply Z.ltb_ge in Ec1. apply Z.ltb_ge in Ec2.
          assert (Hnl : 257 <= is_nlen (w_s wl) <= 286).
          { rewrite Enl. change (is_nlen (w_s (tab_h0 (tab_hw w3)))) with (is_nlen (w_s (tab_hw w3))).
            pose proof (Z.mod_pos_bound (ir_hold (w_r w3)) (2 ^ 5) ltac:(lia)). lia. }
          assert (Hnd : 1 <= is_ndist (w_s wl) <= 30).
          { rewrite End. change (is_ndist (w_s (tab_h0 (tab_hw w3)))) with (is_ndist (w_s (tab_hw w3))).
            assert (0 <= ir_hold (w_r w3) mod 2 ^ 10 / 2 ^ 5)
              by (apply Z.div_pos; [apply Z.mod_pos_bound | ]; lia).
            lia. }
          pose proof (tab_res_O v C RNG FP HP HP_mf ITC b wl wl' I0 R1 M4 (x :: bs') k HL HP4 Ebi ltac:(discriminate) X Bd
                        Hmwl L7 Ll' Hnl Hnd (Hbytes _ Ebi)) as P2.
          rewrite <- Erer in P2.
          assert (P3 : match back_table_am (refill (b_w b) (x :: bs')) with
                       | ARun true w4 => exists R4 M5 I4,
                           mstepsF s6a_segs RNG (mkst R1 (zw AddrAU.f_ib_in) M4 s6a_rom) (mkst R4 (zw tab_L) M5 s6a_rom)
                           /\ ib_mframeS v SCR M4 M5 /\ clr v HP (mkB w4 (true, x :: bs') (b_o b)) I4 R4 M5
                       | ARun false w4 => exists R4 M5 I4,
                           mstepsF s6a_segs RNG (mkst R1 (zw AddrAU.f_ib_in) M4 s6a_rom) (mkst R4 (zw pcb_disp) M5 s6a_rom)
                           /\ ib_mframeS v SCR M4 M5 /\ IBMEM v (mkB w4 (true, x :: bs') (b_o b)) I4 M5 /\ HP M5
                           /\ IBHEAD v w4 R4 /\ IBVARS v w4 R4 /\ cell s6a_segs M5 (FA + 376) 8 (ir_left (w_r w4))
                       | ALeave w4 => exists R4 M5 I4 ra,
                           mstepsF s6a_segs RNG (mkst R1 (zw AddrAU.f_ib_in) M4 s6a_rom) (mkst R4 (zw AddrAU.f_ib_in) M5 s6a_rom)
                           /\ ib_mframe v M4 M5 /\ inc v (mkB w4 (true, x :: bs') (b_o b)) I4 R4 M5 ra /\ HP M5
                       | ARet _ _ => False
                       end).
          { revert P2. destruct (back_table_am (refill (b_w b) (x :: bs'))) as [[|] w4 | w4 | rc w4]; intros P2;
              try exact P2.
            destruct P2 as (R4 & M5 & I4 & MS4 & MF5 & HL4 & HP5). exists R4, M5, I4, tab_OR.
            split; [exact MS4|]. split; [exact MF5|]. split; [exact (oll_inc v _ _ _ _ HL4) | exact HP5]. }
          destruct (tab_served b (x :: bs') wl R1 M M4 EA Ebi ltac:(discriminate) A11'
                      (ib_mframe_trans v _ _ _ MF3 MF4) P3) as (R' & M' & pc' & MS' & POST).
          exists R', M', pc'.
          split; [exact (mstepsF_trans s6a_segs RNG _ _ _ MS3 (mstepsF_trans s6a_segs RNG _ _ _ MS1 MS')) | exact POST]. }
    destruct (Z_le_gt_dec 14 (ir_bits (w_r (b_w b)))) as [B14|B13].
    - (* bits >= 14: straight to the counts *)
      destruct (tab_skip RNG M R FA (Z.shiftr (S + 108) 3) (Z.shiftr (S + 136) 3) (ir_bits (w_r (b_w b)))
                  F9 A27 A12 V18 ltac:(lia) Fa2 HS9 ltac:(lia) WF1 WF2 FpF)
        as (R1 & MS1 & FR1).
      fold M1 in MS1.
      assert (HF1 : IBFIX v R1) by (unfold IBFIX; keepr; exact HF).
      assert (HV1 : IBVARS3 (b_w b) R1) by (unfold IBVARS3; keepr; exact (conj V27 (conj V18 V21))).
      apply (AFTER (b_w b) R1 M1 (needbits_k_done 8 14 (b_w b) B14) MS1 MF1
               ltac:(rewrite bset_w_self; exact HM1) HF1 HV1 ltac:(keepr; exact A17) ltac:(keepr; exact A28)
               ltac:(keepr; exact A19) CL1 C2401 C1121 CP1 ltac:(lia) Hh Hin eq_refl eq_refl).
    - (* bits <= 13: NEEDBITS(14) *)
      destruct (tab_head RNG M R FA (Z.shiftr (S + 108) 3) (Z.shiftr (S + 136) 3) (ir_bits (w_r (b_w b)))
                  F9 A27 A12 V18 ltac:(lia) Fa2 HS9 ltac:(lia) WF1 WF2 FpF)
        as (R1 & MS1 & R1_10 & FR1).
      fold M1 in MS1.
      assert (HF1 : IBFIX v R1) by (unfold IBFIX; keepr; exact HF).
      assert (HV1 : IBVARS3 (b_w b) R1) by (unfold IBVARS3; keepr; exact (conj V27 (conj V18 V21))).
      pose proof (tab_need v C RNG FP 8 b I0 R1 M1 HM1 HF1 HV1 R1_10 ltac:(keepr; exact A17) ltac:(keepr; exact A28)
                    ltac:(lia) Hh Hin
                    ltac:(change (Z.of_nat 8) with 8; lia)) as P.
      destruct (NEEDBITS_k 8 14 (b_w b)) as [[] w3 | w2 | rc w3] eqn:EN; [| | contradiction].
      + destruct P as (R3 & M3 & MS3 & MF3 & AG3 & HM3 & HF3 & HV3 & K3 & Hh3 & Hb3 & Hin3 & Ks3 & Kp3 & Kl3).
        apply (AFTER w3 R3 M3 EN (mstepsF_trans s6a_segs RNG _ _ _ MS1 MS3) (ib_mframe_trans v _ _ _ MF1 MF3) HM3 HF3 HV3);
          [| | | | | | | lia | exact Hh3 | exact Hin3 | exact Ks3 | exact Kl3].
        * keepr. exact A17.
        * keepr. exact A28.
        * keepr. exact A19.
        * rewrite Kl3. apply (fcell_ag v C M1); [lia | lia | exact AG3 | exact CL1].
        * apply (fcell_ag v C M1); [lia | lia | exact AG3 | exact C2401].
        * apply (fcell_ag v C M1); [lia | lia | exact AG3 | exact C1121].
        * rewrite Kp3. apply (fcell_ag v C M1); [lia | lia | exact AG3 | exact CP1].
      + destruct P as (R2 & M2 & MS2 & MF2 & AG2 & HM2 & HF2 & Hz2 & E2 & R2_26 & R2_18 & R2_21 & R2_10 & R2_11 & R2_1
                       & R2_19 & FR2 & Hb2 & Hh2 & Hbits2).
        pose proof (tab_am_leaveN (b_w b) w2 EN) as EA.
        assert (El2 : ir_left (w_r w2) = ir_left (w_r (b_w b))) by (rewrite E2; apply pulls_left).
        assert (Ep2 : ir_put (w_r w2) = ir_put (w_r (b_w b))) by (rewrite E2; apply pulls_put).
        assert (CL2 : cell s6a_segs M2 (FA + 376) 8 (ir_left (w_r w2)))
          by (rewrite El2; apply (fcell_ag v C M1); [lia | lia | exact AG2 | exact CL1]).
        assert (C2 : cell s6a_segs M2 (FA + 176) 8 (Z.shiftr (S + 108) 3))
          by (apply (fcell_ag v C M1); [lia | lia | exact AG2 | exact C2401]).
        assert (C2b : cell s6a_segs M2 (FA + 112) 8 (Z.shiftr (S + 136) 3))
          by (apply (fcell_ag v C M1); [lia | lia | exact AG2 | exact C1121]).
        assert (CP2 : cell s6a_segs M2 (FA + 328) 8 (bc_W v + ir_put (w_r w2)))
          by (rewrite Ep2; apply (fcell_ag v C M1); [lia | lia | exact AG2 | exact CP1]).
        assert (MF12 : ib_mframe v M M2) by exact (ib_mframe_trans v _ _ _ MF1 MF2).
        assert (HI : inc v (bset_w b w2) I0 R2 M2 tab_R).
        { unfold inc. rewrite b_w_bset. split; [exact HM2|]. split; [exact HF2|]. split; [exact Hz2|].
          split; [exact CL2|]. split; [exact R2_10|]. split; [exact R2_11|].
          split; [exact R2_1 | left; reflexivity]. }
        destruct (list_eq_dec Z.eq_dec (snd (ZArmsGen.ib_in (b_i b))) []) as [Hn|Hn].
        * rewrite (lift_null back_table_am b w2 EA Hn), (ib_in_fst_nil (b_i b) Hn).
          destruct (tab_in_null bool (bset_w b w2) I0 R2 M2 tab_R HI Hn A11) as (R' & M' & MS' & POST).
          exists R', M', pcb_leave.
          split; [exact (mstepsF_trans s6a_segs RNG _ _ _ MS1 (mstepsF_trans s6a_segs RNG _ _ _ MS2 MS'))|].
          unfold tab_post; cbv beta iota. unfold ib_arm_post in POST |- *. destruct POST as (MF' & POST).
          split; [exact (ib_mframe_trans v _ _ _ MF12 MF') | exact POST].
        * destruct (tab_in_cases b Hn) as (x & bs' & Ebi).
          pose proof A11 as A11'. rewrite Ebi in A11'. cbn [snd] in A11'.
          pose proof (tab_res_N v C RNG FP HP HP_mf ITC b I0 R2 M2 w2 (x :: bs') Hm ltac:(lia) ltac:(lia) EN E2 HM2
                        (HP_mf M M2 HPM MF12) HF2 Hz2 R2_26 R2_18 R2_10 R2_11 R2_1 R2_19
                        ltac:(keepr; exact A19)
                        CL2 C2 C2b CP2 ltac:(rewrite El2; exact Hlf)
                        Hb2 Hh2 Hbits2 Ebi ltac:(discriminate) (Hbytes _ Ebi))
            as P2.
          destruct (tab_served b (x :: bs') w2 R2 M M2 EA Ebi ltac:(discriminate) A11' MF12 P2)
            as (R' & M' & pc' & MS' & POST).
          exists R', M', pc'.
          split; [exact (mstepsF_trans s6a_segs RNG _ _ _ MS1 (mstepsF_trans s6a_segs RNG _ _ _ MS2 MS')) | exact POST].
  Qed.
End Hdr.
End FXG.
