(*            (shared C5               , rules                ):                               ,                 11-15 text                            (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* DRAFT of the both twin (b3, seat of             ): NOT BUILT, NOT REVIEWED. Made by                   from the ASan template                  (md5         ) with the patch list                            (1 patches). CODELENS' literal length over the relation on the both image: cl_lit_rel composes the both IbA_Cl2a.cl_lit against IbA_Cl9a's both clc / cle. Its last conjunct is RE-STATED: the both literal leaves x5 / x6 / x7 = &have / &nlen / &ndist for the loop's check (the ASan one left x24 = &codes). cl_lit_mem is the template's. The header's words are the template's and STALE. *)
(* ZIB_A, arm group TABLE (       ,           ): the ASan twin of                 CODELENS's literal length over the
   relation (cl_lit_rel), on IbA_Cl2a.cl_lit: from here (clc, cl_C) with val < 16 to the loop's check (cle, cl_J) at
   litw. ASan stores have + 1 first and lens[have] = val second (as the order loop's IbA_Tab9a.ol_mem). *)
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
  InflateFast InflateArms InfBack InflateGarbBase InflateInv InflateInvTab InfBackClinv.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require DAUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowE1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowSym.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S Require Import InflMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require ZArmsGen.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require IbA_Sto6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbLib6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbMem6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbPull6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbIn6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_Tab0a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_Tab1a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_Tab3a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_Tab6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_Tab8a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_Tab9a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_Tab11a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_Tab13a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_Tab16a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_Cl1a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_Cl1b. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_Cl2a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_ClMa. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_Cl9a.
Import ListNotations.
Local Open Scope Z_scope.
#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

Section ClLit.
  Variable v : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.ibcv.
  Hypothesis C : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.ibctx v.
  Variable RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint.
  Hypothesis FP : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbFp6a.IBFP v RNG.
  Variable HP : (word -> option byte) -> Prop.
  Hypothesis HP_mf : forall M M', HP M -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.ib_mframe v M M' -> HP M'.
  Local Abbreviation FA := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.fa_of (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.bc_sp v)).
  Local Abbreviation S := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.bc_S v).
  Local Abbreviation CP := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.bc_CP v).
  Local Abbreviation NF := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.bc_NF v).

  (** a literal's stores: have + 1, then lens[have] = val; IBMEM for the new state *)
  Lemma cl_lit_mem : forall (bx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.ibst) (I0 : Z) (M : word -> option byte) (w : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iw) (hb vl : Z),
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.IBMEM v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.bset_w bx w) I0 M -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_have (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_s w) < 316 -> 0 <= vl < 16 ->
    let w' := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.wset_s (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_ClMa.dropw hb w) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iset_have (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iset_lens (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_s (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_ClMa.dropw hb w))
                (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_set (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_lens (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_s (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_ClMa.dropw hb w))) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_have (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_s (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_ClMa.dropw hb w))) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.wrap16 vl)))
                (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.wrap32 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_have (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_s (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_ClMa.dropw hb w)) + 1))) in
    let M' := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes M (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 156)) (Z_to_le_bytes 4 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_have (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_s w) + 1)))
                     (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 168 + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_have (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_s w) * 2 ^ 1)) (Z_to_le_bytes 2 vl) in
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.IBMEM v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.bset_w bx w') I0 M' /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.ib_mframe v M M'.
  Proof using C.
    intros bx I0 M w hb vl HM Hh Hv w' M'.
    pose proof (bx_S v C) as (CS1 & CS2 & CS3).
    pose proof (ibmem_sfree_a v C (bset_w bx w) I0 M (S + 156) (Z_to_le_bytes 4 (is_have (w_s w) + 1)) HM ltac:(lia)
                  ltac:(tb_len)) as HM1.
    pose proof (ibmem_sf v _ _ _ HM1) as SF1. cbn [b_w bset_w] in SF1.
    pose proof (sf_lens v C (w_s w) _ (is_have (w_s w)) vl SF1 ltac:(lia) ltac:(lia)) as SF2.
    assert (EM' : M' = wbytes (wbytes M (zw (S + 156)) (Z_to_le_bytes 4 (is_have (w_s w) + 1)))
                              (zw (S + 168 + 2 * is_have (w_s w))) (Z_to_le_bytes 2 vl)).
    { subst M'. f_equal. f_equal. lia. }
    assert (Es : w_s w' = iset_have (iset_lens (w_s w) (arr_set (is_lens (w_s w)) (is_have (w_s w)) vl))
                                    (wrap32 (is_have (w_s w) + 1))).
    { subst w'. cbn [w_s wset_s dropw wset_r]. rewrite wrap16_id by lia. reflexivity. }
    assert (SF3 : ib_sfields v (w_s w')
                    (wbytes (wbytes M (zw (S + 156)) (Z_to_le_bytes 4 (is_have (w_s w) + 1)))
                            (zw (S + 168 + 2 * is_have (w_s w))) (Z_to_le_bytes 2 vl)))
      by (rewrite Es; exact SF2).
    pose proof (ibmem_sw1 v C (bset_w bx w) w' I0 (wbytes M (zw (S + 156)) (Z_to_le_bytes 4 (is_have (w_s w) + 1)))
                  (S + 168 + 2 * is_have (w_s w)) (Z_to_le_bytes 2 vl) HM1 ltac:(lia) ltac:(tb_len) SF3
                  eq_refl eq_refl eq_refl eq_refl) as HM2.
    rewrite bset_w_twice in HM2.
    rewrite EM'. split; [exact HM2|].
    apply (ib_mframe_trans v _ (wbytes M (zw (S + 156)) (Z_to_le_bytes 4 (is_have (w_s w) + 1))) _); clA_mfr 3.
  Qed.

  (* BOTH (b3): the literal leaves t0 / t1 / t2 = x5 / x6 / x7 = &have / &nlen / &ndist (the loop's check reads
     them); no register holds &codes *)
  Lemma cl_lit_rel : forall (bx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.ibst) (I0 : Z) (R : bvmap 5 word) (M : word -> option byte) (here : Z),
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_Cl9a.clc v HP bx I0 R M here -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_val here < 16 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBackClinv.bk_clinv (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_s (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_ClMa.litw here (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w bx))) ->
    exists R1 M1, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_Cl1a.cl_C) M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_Cl2a.cl_J) M1 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.ib_mframe v M M1 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_Cl9a.cle v HP (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.bset_w bx (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_ClMa.litw here (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w bx))) I0 R1 M1
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R1 5 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.bc_S v + 156) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R1 6 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.bc_S v + 148) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R1 7 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.bc_S v + 152).
  Proof using C FP HP_mf.
    fp_ctx v C RNG FP.
    intros bx I0 R M here HC Hv HI'.
    destruct HC as (HM & HPM & HF & HV & TK & T2 & TC & G17 & G28 & G29 & G30 & G31 & C104 & C120 & C144 & Hnx & HI
                    & Hm & Hn & Hz & Hlt & (i & Hi & Ehere) & G12 & G22 & G20 & G18 & Hhe & Hcb & Hcbb).
    clA_ctx v C HM.
    pose proof (bm_arrs _ _ _ _ HM) as (L1 & L2 & L3 & Cl & Cw & Cc & B1 & B2 & B3 & _).
    (* BOTH (b3): the frame slots by their both numbers; slot 424 holds lnot lens, read as an unsigned cell *)
    assert (C432 : cell s6a_segs M (FA + 432) 8 (S + 168)) by tb_fs.
    assert (C416 : cell s6a_segs M (FA + 416) 8 (S + 156)) by tb_fs.
    assert (C232 : cell s6a_segs M (FA + 232) 8 (S + 148)) by tb_fs.
    assert (C192 : cell s6a_segs M (FA + 192) 8 (S + 152)) by tb_fs.
    assert (C424n : cell s6a_segs M (FA + 424) 8 (- (S + 168) - 1)) by tb_fs.
    assert (C424 : cell s6a_segs M (FA + 424) 8 (2 ^ 64 - (S + 168) - 1)).
    { replace (2 ^ 64 - (S + 168) - 1) with ((- (S + 168) - 1) mod 2 ^ 64)
        by (symmetry; apply (Z.mod_unique _ _ (-1)); lia).
      unfold cell in C424n |- *. rewrite Z_to_le_bytes_mod64 by lia. exact C424n. }
    pose proof HF as (F2 & F8 & F9 & F23 & F3 & F4). pose proof HV as (V25 & V21 & V24).
    pose proof TK as (T27 & T19 & CL & TF & Hlf & CPt & Hb & Hh & Hin).
    pose proof TC as (A128 & A132 & A136 & A140).
    pose proof HI as (Hnl & Hnd & Hhv & _).
    assert (HFA : 0 < FA < 2 ^ 59) by lia. assert (HS : 0 < S < 2 ^ 47) by lia.
    assert (HFN : 504 <= bc_sp v - FA) by lia.
    assert (AmF : amem_rng FA (bc_sp v - FA)) by (clear - Am_F Fa1 Fa2; unfold amem_rng in *; lia).
    assert (WS : forall x : word, S + 156 <= bv_unsigned x < S + 160 -> M x <> None)
      by (intros y Hy; apply (bm_map_S _ _ _ _ HM); lia).
    assert (WL : forall x : word, S + 168 <= bv_unsigned x < S + 808 -> M x <> None)
      by (intros y Hy; apply (bm_map_S _ _ _ _ HM); lia).
    set (w := b_w bx) in *. set (s := w_s w) in *.
    set (hold := ir_hold (w_r w)) in *. set (bits := ir_bits (w_r w)) in *.
    set (h := is_have s) in *.
    assert (H64 : 0 <= hold < 2 ^ 64).
    { split; [lia|]. eapply Z.lt_le_trans; [apply Hh|]. apply Z.pow_le_mono_r; lia. }
    pose proof (code_val_range here) as Rv.
    subst here.
    assert (Hb64 : bits < 64) by lia.
    assert (Hh316 : 0 <= h < 316) by lia.
    pose proof (cl_lit RNG M R FA S (bc_sp v - FA) hold bits h (arr_get (is_codes s) i)) as W. clA_feed W.
    destruct W as (R1 & MS & R1_25 & R1_21 & R1_5 & R1_6 & R1_7 & FR1).
    destruct (cl_lit_mem bx I0 M w (code_bits (arr_get (is_codes s) i)) (code_val (arr_get (is_codes s) i))
                ltac:(rewrite bset_w_self; exact HM) ltac:(fold s h; lia) ltac:(lia)) as (HM1 & MF1).
    fold s h in HM1, MF1.
    set (Mp := wbytes (wbytes M (zw (S + 156)) (Z_to_le_bytes 4 (h + 1)))
                      (zw (S + 168 + h * 2 ^ 1)) (Z_to_le_bytes 2 (code_val (arr_get (is_codes s) i)))) in *.
    set (hb := code_bits (arr_get (is_codes s) i)) in *.
    set (vl := code_val (arr_get (is_codes s) i)) in *.
    assert (Ew : wset_s (dropw hb w) (iset_have (iset_lens (w_s (dropw hb w))
                   (arr_set (is_lens (w_s (dropw hb w))) (is_have (w_s (dropw hb w))) (wrap16 vl)))
                   (wrap32 (is_have (w_s (dropw hb w)) + 1))) = litw (arr_get (is_codes s) i) w) by reflexivity.
    rewrite Ew in HM1.
    exists R1, Mp. split; [exact MS|]. split; [exact MF1|]. split; [| split; [exact R1_5 | split; [exact R1_6 | exact R1_7]]].
    (* litw's fields *)
    assert (Lh : is_have (w_s (litw (arr_get (is_codes s) i) w)) = h + 1)
      by (unfold litw, dropw; cbn [w_s wset_s wset_r is_have iset_have iset_lens]; apply wrap32_id; lia).
    assert (Lhold : ir_hold (w_r (litw (arr_get (is_codes s) i) w)) = hold / 2 ^ hb)
      by (unfold litw, dropw; cbn [w_r wset_s wset_r ir_hold irset_bits irset_hold]; apply Z.shiftr_div_pow2; lia).
    assert (Lbits : ir_bits (w_r (litw (arr_get (is_codes s) i) w)) = bits - hb)
      by (unfold litw, dropw; cbn [w_r wset_s wset_r ir_bits irset_bits irset_hold]; apply wrap32_id; lia).
    assert (Lr : forall f : iregs -> Z, (forall r, f (irset_bits (irset_hold r (Z.shiftr (ir_hold r) hb))
                                                   (wrap32 (ir_bits r - hb))) = f r) ->
                 f (w_r (litw (arr_get (is_codes s) i) w)) = f (w_r w)).
    { intros f Hf. unfold litw, dropw. cbn [w_r wset_s wset_r]. apply Hf. }
    assert (Lc : w_c (litw (arr_get (is_codes s) i) w) = w_c w) by reflexivity.
    assert (Lst : forall f : inflate_state -> Z, (forall s0 x y, f (iset_have (iset_lens s0 x) y) = f s0) ->
                  f (w_s (litw (arr_get (is_codes s) i) w)) = f s).
    { intros f Hf. unfold litw, dropw. cbn [w_s wset_s wset_r]. apply Hf. }
    assert (Wo : forall a n y, 0 <= a -> a + Z.of_nat n <= 2 ^ 64 -> (a + Z.of_nat n <= S + 156 \/ S + 160 <= a) ->
                   (a + Z.of_nat n <= S + 168 + h * 2 ^ 1 \/ S + 168 + h * 2 ^ 1 + 2 <= a) ->
                   cell s6a_segs M a n y -> cell s6a_segs Mp a n y).
    { intros a n y H0 H3 H1 H2 Cy. subst Mp.
      apply cell_write_other; [apply cell_write_other; [exact Cy| ..]| ..]; rewrite ?length_Z_to_le_bytes; lia. }
    unfold cle. rewrite b_w_bset.
    split; [exact HM1|]. split; [exact (HP_mf M Mp HPM MF1)|].
    split; [unfold IBFIX; clA_keepr; exact HF|].
    split.
    { unfold IBVARS3. rewrite Lhold, Lbits. split; [exact R1_25|]. split; [exact R1_21|].
      clA_keepr. exact V24. }
    split.
    { unfold tkeepc. cbv zeta. rewrite Lbits, Lhold.
      change (ir_left (w_r (litw (arr_get (is_codes s) i) w))) with (ir_left (w_r w)).
      change (ir_have (w_r (litw (arr_get (is_codes s) i) w))) with (ir_have (w_r w)).
      change (ir_next (w_r (litw (arr_get (is_codes s) i) w))) with (ir_next (w_r w)).
      change (ir_put (w_r (litw (arr_get (is_codes s) i) w))) with (ir_put (w_r w)).
      rewrite Lc.
      split; [clA_keepr; exact T27|]. split; [clA_keepr; exact T19|].
      split; [apply Wo; [lia | cbn; lia | cbn; lia | cbn; lia | exact CL]|].
      split; [subst Mp; apply tfr_w; [exact C | apply tfr_w; [exact C | exact TF | ..] | ..]; tb_len|].
      split; [exact Hlf|]. split; [apply Wo; [lia | cbn; lia | cbn; lia | cbn; lia | exact CPt]|]. split; [lia|].
      split; [split; [apply Z.div_pos; [lia | apply Z.pow_pos_nonneg; lia] | apply shiftr_lt_pow2; lia]|].
      exact Hin. }
    split.
    { destruct T2 as (B8 & B272 & B264). unfold tfr2.
      split; [apply Wo; [lia | cbn; lia | cbn; lia | cbn; lia | exact B8]|].
      split; [apply Wo; [lia | cbn; lia | cbn; lia | cbn; lia | exact B272]
             | apply Wo; [lia | cbn; lia | cbn; lia | cbn; lia | exact B264]]. }
    split.
    { unfold tcells.
      rewrite (Lst is_ncode) by reflexivity. rewrite (Lst is_nlen) by reflexivity. rewrite (Lst is_ndist) by reflexivity.
      rewrite Lh.
      split; [apply Wo; [lia | cbn; lia | cbn; lia | cbn; lia | exact A128]|].
      split; [apply Wo; [lia | cbn; lia | cbn; lia | cbn; lia | exact A132]|].
      split; [apply Wo; [lia | cbn; lia | cbn; lia | cbn; lia | exact A136]|].
      subst Mp. apply cell_write_other; [apply cell_write_same; tb_zl | ..]; tb_len. }
    split; [clA_keepr; exact G17|]. split; [clA_keepr; exact G28|]. split; [clA_keepr; exact G29|].
    split; [clA_keepr; exact G30|]. split; [clA_keepr; exact G31|].
    split; [apply Wo; [lia | cbn; lia | cbn; lia | cbn; lia | exact C104]|].
    split; [rewrite (Lst is_lenbits) by reflexivity; apply Wo; [lia | cbn; lia | cbn; lia | cbn; lia | exact C120]|].
    split; [rewrite (Lst is_next) by reflexivity; apply Wo; [lia | cbn; lia | cbn; lia | cbn; lia | exact C144]|].
    split; [rewrite (Lst is_next) by reflexivity; exact Hnx|].
    split; [exact HI'|]. split; [rewrite (Lst is_mode) by reflexivity; exact Hm|]. split; [exact Hn | exact Hz].
  Qed.
End ClLit.
End FXG.
