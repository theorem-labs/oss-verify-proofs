(*            (shared C5               , rules                ):                                  ,                 11-15 text                               (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*                             (      ): over                                                                 2 border Require(s) re-pointed at the twin's D17b/ texts, 11 line(s) changed; nothing else differs *)
(* b2 (                ), seat of             ,             the both image's edition of                     (ASan text md5         , first 8): LEN's len_k for a literal with room left, the end of a block and an invalid code, over the walk's relation, a MIDDLE text re-made over the both walks                        (ll_room, ll_store) and IbA_LenLit1a (ll_eob, ll_bad); no machine step of its own. BARE heads. THE STATEMENTS ARE RE-STATED (rows:                          , section 4). What differs from the ASan text: (1) the premises at ls_E are conjuncts of                                  op in a1 (x11), a7 (x17) = NF + 32, t3 (x28) = 2, left's frame cell FA + 376, and for the literal the cells (S + 108) = here.val and (FA + 272) = &length's shadow address (the ASan text: op in a0, left in s3, &length's shadow address in s4, put's spill in frame 296); (2) the end is b3's both ib_arm_post: IBHEAD is IBFIX with x17 and x28, IBVARS is hold / bits / have, left's cell is FA + 376; put is IBMEM's cell FA + 328 (bm_put), so (3) ibmem_lit covers the literal's FOUR stores in the both order (the byte at put, left's cell 376, mode := LEN, put's cell 328 := put + 1) with b3's ibmem_f400 (the cell 376), ibmem_sstore and ibmem_put (the cell 328); the ASan text's ibmem_rw is not needed and is not in this text; (4) the end of a block and the invalid code make no store of left (the both dispatch keeps left in its cell). ibmem_win1L is the ASan text's, word for word (as       's                                    ). Other comments are the ASan text's and may name ASan numbers. *)
(* ZIB_A, arm group LEN (g-residue,           ): LEN's len_k for a literal with room left, the end of a block and an
   invalid code, over the walk's relation on the dsl ASan image (the twin of                  ): from the symbol's end
   ls_E to the dispatch, with IbA_LenLit1b.ll_room / ll_store, IbA_LenLit1a.ll_eob / ll_bad. The model's len_k cases
   are P's (IbA_LenLit2p, required without Import: its ll_* are P's walks). ibmem_win1L is a copy of
   IbA_DistCopy3a.ibmem_win1: the LEN texts import no Dist text. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState InflateArms InfBack.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require StackA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowE1.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require ShadowSym. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Callee6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S Require Import InflMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require ZArmsGen.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6BP Require Import IbA_LenSym0p. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6BP Require IbA_LenLit2p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbLib6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbRt6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbMem6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbStk6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbWin6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbIn6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbFp6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_Sto6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_DistPre. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_LenLit1a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_LenLit1b.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Local Ltac keepr :=
  repeat match goal with
  | H : forall q, @?P q -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr ?R' q = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr ?R q |- context [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr ?R' ?r] => rewrite (H r) by reflexivity
  end.
Local Ltac fsl Hfr :=
  apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbLib6a.ib_fslot _ _); [exact Hfr | unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.ib_fslots; cbn [In]; repeat (first [left; reflexivity | right])].
Local Ltac cellsthru :=
  lazymatch goal with
  | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cells _ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes _ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw _) _) _ _ _ _ _ =>
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cells_write_other; [cellsthru | ..]; rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ]; lia
  | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cells _ _ _ _ _ _ _ => assumption
  end.
(* a store chain inside the ranges ib_mframe lets change *)
Local Ltac mfc :=
  split; [intros ? ?; repeat apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.StoreOk.wbytes_grows; assumption|];
  intros ? ? ? ? ? ? ? ? ?; rewrite !OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.wbytes_inside; rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.length_Z_to_le_bytes;
  first [reflexivity | cbn [Z.of_nat Pos.of_succ_nat Pos.succ]; lia].
(* a store chain outside the state block and strm->msg (ibmem_sstore's premise) *)
Local Ltac hoc :=
  intros ? ? ?; rewrite !OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.wbytes_inside; rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.length_Z_to_le_bytes;
  first [reflexivity | cbn [Z.of_nat Pos.of_succ_nat Pos.succ]; lia].

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.
Section Lit.
  Variable v : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.ibcv.
  Hypothesis C : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.ibctx v.
  Variable RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint.
  Hypothesis FP : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbFp6a.IBFP v RNG.
  Local Abbreviation S := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.bc_S v). Local Abbreviation FA := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.fa_of (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.bc_sp v)). Local Abbreviation CP := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.bc_CP v).
  Local Abbreviation W := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.bc_W v). Local Abbreviation WN := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.bc_WN v). Local Abbreviation ZP := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.bc_ZP v).
  Local Abbreviation CSP := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.bc_CSP v). Local Abbreviation NF := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.bc_NF v).

  (** a plain store into the window: the model's window takes the blit (a copy of IbA_DistCopy3a.ibmem_win1) *)
  Lemma ibmem_win1L : forall (b : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.ibst) (I0 : Z) (M : word -> option byte) (d : Z) (bs : list byte) (src : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr)
                             (so : Z),
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.IBMEM v b I0 M -> 0 <= d -> d + Z.of_nat (length bs) <= WN ->
    d + Z.of_nat (length bs) <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_len (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_window (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_s (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b))) ->
    (forall k, 0 <= k < Z.of_nat (length bs) -> bv_unsigned (nth (Z.to_nat k) bs (Z_to_bv 8 0)) = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get src (so + k)) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.IBMEM v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.bset_w b (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.wset_s (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iset_window (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_s (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b))
                (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_blit (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_window (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_s (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b))) d src so (Z.of_nat (length bs)))))) I0
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes M (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (W + d)) bs).
  Proof using C.
    intros b I0 M d bs src so HM Hd0 HdW Hdl Hsrc.
    pose proof (bx_CSP v C) as (CC'1 & CC'2 & CC'3). pose proof (bx_W v C) as (CW1 & CW2 & CW3).
    pose proof (bx_am v C) as (Am_C & _ & _ & _ & _ & _ & Am_W & _).
    unfold IB_CSTK in Am_C, CC'1.
    assert (CSPm : CSP mod 8 = 0) by (clear - CC'3; Z.div_mod_to_equations; lia).
    apply (ibmem_wcpy v C b I0 M _ d bs src so HM Hd0 HdW Hdl Hsrc).
    - apply agree_out_refl.
    - pose proof (bm_sh _ _ _ _ HM) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Stk).
      pose proof (proj2 (proj1 (stk16_split M CSP CSPm ltac:(lia)) Stk)) as S4.
      unfold Callee6a.AM_STK. unfold StackA.stk_shz0 in S4 |- *.
      eapply ShadowE1.shz0_agree with (F := [(W + d, Z.of_nat (length bs))]); [| | exact S4].
      + apply agree_out_wbytes; [apply agree_out_refl | lia | lia |].
        intros x Hx. cbn [in_franges]. lia.
      + intros x Hx Hin. cbn [in_franges] in Hin. destruct Hin as [Hin|[]].
        assert (AmC4 : amem_rng (CSP - 4096) 4096) by (unfold amem_rng in *; lia).
        exact (no_shadow_in W WN (CSP - 4096) 4096 x Am_W AmC4 ltac:(lia) ltac:(lia) Hx).
    - intros x Hx. apply wbytes_grows, Hx.
    - apply mem_inv_wbytes; [exact (bm_inv _ _ _ _ HM) | lia | lia |].
      intros x Hx. apply (bm_map_W _ _ _ _ HM). lia.
  Qed.

  (** b2, both image: a literal's four stores in the code's order (the byte at put, left's cell 376, mode := LEN again,
      put's cell 328 := put + 1) keep IBMEM for put_byte's state *)
  Lemma ibmem_lit : forall (b : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.ibst) (I0 : Z) (M : word -> option byte) (val lf : Z),
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.IBMEM v b I0 M -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_mode (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_s (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b)) = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.LEN -> 0 <= val < 256 -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_put (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b)) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_put (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b)) + 1 <= WN -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_put (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b)) + 1 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_len (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_window (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_s (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b))) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.IBMEM v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.bset_w b (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.put_byte (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b) val)) I0
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes M (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (W + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_put (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b)))) (Z_to_le_bytes 1 val)) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (FA + 376))
                              (Z_to_le_bytes 8 lf)) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 8)) (Z_to_le_bytes 4 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.LEN)) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (FA + 328))
              (Z_to_le_bytes 8 (W + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_put (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b)) + 1))).
  Proof using C.
    intros b I0 M val lf HM Hm Hv Hp HpW HpL.
    pose proof (bx_sp v C) as (Csp1 & Csp2 & Csp3 & Csp4). pose proof (bx_S v C) as (CS1 & CS2 & CS3).
    pose proof (bx_W v C) as (CW1 & CW2 & CW3). pose proof (bx_ZP v C) as (CZ1 & CZ2 & CZ3).
    pose proof (bx_am v C) as (Am_C & Am_F & Am_N & Am_Z & Am_S & Am_P & Am_W & _).
    pose proof (fa_of_bounds (bc_sp v)) as (Fa1 & Fa2). unfold IB_SAVE in *.
    assert (S47 : S + 7176 <= 2 ^ 47) by (clear - Am_S; unfold amem_rng, SHB, HIGHMEM_LO in Am_S; lia).
    assert (W47 : W + WN <= 2 ^ 47) by (clear - Am_W CW1; unfold amem_rng, SHB, HIGHMEM_LO in Am_W; lia).
    assert (Z47 : ZP + 112 <= 2 ^ 47) by (clear - Am_Z; unfold amem_rng, SHB, HIGHMEM_LO in Am_Z; lia).
    pose proof (bx_d_SW v C) as DSW. pose proof (bx_d_ZS v C) as DZS.
    (* 1: the byte into the window *)
    pose proof (ibmem_win1L b I0 M (ir_put (w_r (b_w b))) (Z_to_le_bytes 1 val)
                  (arr_make 1 (Z.land val 255)) 0 HM Hp
                  ltac:(rewrite length_Z_to_le_bytes; cbn; lia) ltac:(rewrite length_Z_to_le_bytes; cbn; lia)
                  (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6BP.IbA_LenLit2p.byte1_fact val Hv)) as HM1.
    match type of HM1 with IBMEM _ ?B _ ?MM => set (B1 := B) in HM1; set (M1 := MM) in HM1 |- * end.
    (* 2: left's frame cell *)
    pose proof (ibmem_f400 v B1 I0 M1 lf C HM1) as HM2.
    match type of HM2 with IBMEM _ _ _ ?MM => set (M2 := MM) in HM2 |- * end.
    (* 3: mode := LEN (it is LEN already) *)
    pose proof (ibmem_sf v _ I0 M2 HM2) as (Smode & Slast & Sws & Swh & Swp & Swin & Stabs & Sarrs).
    destruct (bm_zs _ _ _ _ HM2) as ((ma & Cm) & _).
    assert (SF : ib_sfields v (w_s (b_w B1)) (wbytes M2 (zw (S + 8)) (Z_to_le_bytes 4 LEN))).
    { unfold ib_sfields.
      split; [apply cell_ws; [lia | symmetry; exact Hm | lia | lia]|].
      split; [cthru|]. split; [cthru|]. split; [cthru|]. split; [cthru|]. split; [cellsthru|].
      split.
      { intros Hd. destruct (Stabs Hd) as (T104 & T112 & T120 & T124 & Tc).
        split; [cthru|]. split; [cthru|]. split; [cthru|]. split; [cthru|].
        intros o Ho. specialize (Tc o Ho). cellsthru. }
      arrs_w Sarrs. }
    assert (HM3 : IBMEM v (bset_w B1 (b_w B1)) I0 (wbytes M2 (zw (S + 8)) (Z_to_le_bytes 4 LEN))).
    { apply (ibmem_sstore v B1 (b_w B1) I0 M2 _ C HM2).
      - intros x Hx; apply wbytes_grows, Hx.
      - hoc.
      - exact SF.
      - exists ma. cthru.
      - reflexivity.
      - reflexivity.
      - reflexivity.
      - reflexivity. }
    match type of HM3 with IBMEM _ _ _ ?MM => set (M3 := MM) in HM3 |- * end.
    (* 4: put's frame cell := put + 1 *)
    replace (W + ir_put (w_r (b_w b)) + 1) with (W + (ir_put (w_r (b_w b)) + 1)) by lia.
    pose proof (ibmem_put v _ I0 M3 (ir_put (w_r (b_w b)) + 1) C HM3 ltac:(lia)) as HM4.
    (* the state is put_byte's (no store) *)
    pose proof (ibmem_sf v _ I0 _ HM4) as SF4.
    destruct (bm_zs _ _ _ _ HM4) as ((ma4 & Cm4) & _).
    exact (ibmem_sstore v _ (put_byte (b_w b) val) I0 _ _ C HM4 (fun x Hx => Hx) (fun x _ _ => eq_refl) SF4
             (ex_intro _ ma4 Cm4) eq_refl eq_refl eq_refl eq_refl).
  Qed.

  (** a literal with room left: the byte at put, put + 1, left - 1; back at the dispatch *)
  Lemma ll_arm_lit_roomA : forall (b : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.ibst) (I0 : Z) (R : bvmap 5 word) (M : word -> option byte) (here : Z),
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.IBMEM v b I0 M -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.IBFIXL v R -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_Sto6a.IBVARS3S (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b) R -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 11 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_op here) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 17 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (NF + 32) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 28 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw 2 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (S + 108) 4 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_val here) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (FA + 376) 8 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_left (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b))) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (FA + 272) 8 ((S + 108) / 2 ^ 3 + 2147450880) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_mode (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_s (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b)) = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.LEN -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_length (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_s (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b)) = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_val here -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_op here = 0 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_val here < 256 ->
    0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_put (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b)) -> 0 < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_left (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b)) < 2 ^ 31 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_put (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b)) + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_left (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b)) <= WN ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_put (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b)) + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_left (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b)) <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_len (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_window (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_s (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b))) ->
    exists R' M' pc', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_DistPre.ls_E) M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw pc') M' OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.ib_arm_post v (match OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6BP.IbA_LenSym0p.len_k here b with OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.BOk _ _ b2 => OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.BOk bool true b2 | OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.BOut _ b2 => OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.BOut bool b2 end)
                     M R' M' pc'.
  Proof using C FP.
    intros b I0 R M here HM HF HV G11 G17 G28 C92 C376 C272 Hm Hlen Hop Hval Hp Hl HpN HpL.
    pose proof (bx_sp v C) as (Csp1 & Csp2 & Csp3 & Csp4). pose proof (bx_S v C) as (CS1 & CS2 & CS3).
    pose proof (bx_CP v C) as (CC1 & CC2 & CC3). pose proof (bx_W v C) as (CW1 & CW2 & CW3).
    pose proof (bx_am v C) as (Am_C & Am_F & Am_N & Am_Z & Am_S & Am_P & Am_W & _).
    pose proof (fa_of_bounds (bc_sp v)) as (Fa1 & Fa2). unfold IB_SAVE in *.
    assert (S47 : S + 7176 <= 2 ^ 47) by (clear - Am_S; unfold amem_rng, SHB, HIGHMEM_LO in Am_S; lia).
    assert (W47 : W + WN <= 2 ^ 47) by (clear - Am_W CW1; unfold amem_rng, SHB, HIGHMEM_LO in Am_W; lia).
    assert (AmF : amem_rng FA 504) by (clear - Am_F Fa1 Fa2; unfold amem_rng in *; lia).
    assert (DSF : S + 7176 <= FA \/ FA + 504 <= S).
    { assert (P : forall x, S <= x < S + 7176 -> ~ (FA <= x < FA + (bc_sp v - FA))).
      { intros x Hx. pose proof (proj1 (proj2 (bx_d_sS v C x Hx))) as H. lia. }
      pose proof (ptw_iv S 7176 FA (bc_sp v - FA) ltac:(lia) ltac:(lia) P). lia. }
    assert (DWF : W + WN <= FA \/ FA + 504 <= W).
    { assert (P : forall x, W <= x < W + WN -> ~ (FA <= x < FA + (bc_sp v - FA))).
      { intros x Hx. pose proof (proj1 (proj2 (bx_d_sW v C x Hx))) as H. lia. }
      pose proof (ptw_iv W WN FA (bc_sp v - FA) ltac:(lia) ltac:(lia) P). lia. }
    assert (DSW : S + 7176 <= W \/ W + WN <= S) by exact (bx_d_SW v C).
    pose proof (bx_ZP v C) as (CZ1 & CZ2 & CZ3).
    assert (Z47 : ZP + 112 <= 2 ^ 47) by (clear - Am_Z; unfold amem_rng, SHB, HIGHMEM_LO in Am_Z; lia).
    pose proof HF as (F2 & F8 & F9 & F23 & F3 & F4).
    pose proof (bm_fr _ _ _ _ HM) as Hfr.
    pose proof (bm_sh _ _ _ _ HM) as (_ & _ & ZS & _ & _ & ZW & _).
    pose proof (code_val_range here) as Rv.
    rewrite Hop in G11.
    destruct (ll_room RNG M R FA (ir_left (w_r (b_w b))) F9 G11 ltac:(lia) Hl C376 (fp_frame472 v RNG FP C))
      as (R1 & MS1 & R1_10 & FR1).
    destruct (ll_store M R1 FA S W WN (W + ir_put (w_r (b_w b))) (ir_left (w_r (b_w b))) (code_val here) RNG
                ltac:(keepr; exact F9) ltac:(keepr; exact F23) ltac:(keepr; exact G28)
                ltac:(lia) ltac:(lia) CS3 ltac:(lia) ltac:(lia) W47 ltac:(lia) Hl ltac:(lia) DSF DWF DSW AmF Am_S Am_W
                ZS ZW (bm_put _ _ _ _ HM) C272 ltac:(fsl Hfr) C92 ltac:(fsl Hfr) C376 ltac:(fsl Hfr) ltac:(fsl Hfr)
                ltac:(intros x Hx; apply (bm_map_W _ _ _ _ HM); lia)
                ltac:(intros x Hx; apply (bm_map_f _ _ _ _ HM); lia)
                ltac:(intros x Hx; apply (bm_map_S _ _ _ _ HM); lia)
                ltac:(intros x Hx; apply (bm_map_f _ _ _ _ HM); lia)
                (fp_frame472 v RNG FP C) (fp_S v RNG FP) (fp_shS v RNG FP C) (fp_W v RNG FP) (fp_shW v RNG FP))
      as (R2 & MS2 & FR2).
    rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6BP.IbA_LenLit2p.len_k_lit_room b here Hop ltac:(lia)), Hlen.
    pose proof (ibmem_lit b I0 M (code_val here) (ir_left (w_r (b_w b)) - 1) HM Hm ltac:(lia) Hp ltac:(lia) ltac:(lia))
      as HM3.
    eexists R2, _, pcb_disp. split; [exact (mstepsF_trans s6a_segs RNG _ _ _ MS1 MS2)|].
    unfold ll_mem.
    split; [mfc|].
    split; [reflexivity|].
    split; [exists I0; exact HM3|].
    cbn [b_w bset_w].
    assert (EL : ir_left (w_r (put_byte (b_w b) (code_val here))) = ir_left (w_r (b_w b)) - 1)
      by (cbn [put_byte w_r irset_left irset_put ir_left]; rewrite wrap32_id by lia; reflexivity).
    split.
    { split; [unfold IBFIX; keepr; repeat split; assumption|]. split; [keepr; exact G17 | keepr; exact G28]. }
    split.
    { unfold IBVARS. cbv zeta. cbn [put_byte w_r irset_left irset_put ir_hold ir_bits ir_have]. keepr.
      destruct HV as (V25 & V21 & V24). split; [exact V25|]. split; [exact V21 | exact V24]. }
    rewrite EL. cthru.
  Qed.

  (** the end of the block: mode := TYPE *)
  Lemma ll_arm_eobA : forall (b : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.ibst) (I0 : Z) (R : bvmap 5 word) (M : word -> option byte) (here : Z),
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.IBMEM v b I0 M -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.IBFIXL v R -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_Sto6a.IBVARS3S (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b) R -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 11 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_op here) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 17 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (NF + 32) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 28 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw 2 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (FA + 376) 8 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_left (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b))) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_op here <> 0 -> Z.land (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_op here) 32 <> 0 ->
    exists R' M' pc', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_DistPre.ls_E) M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw pc') M' OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.ib_arm_post v (match OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6BP.IbA_LenSym0p.len_k here b with OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.BOk _ _ b2 => OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.BOk bool true b2 | OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.BOut _ b2 => OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.BOut bool b2 end)
                     M R' M' pc'.
  Proof using C FP.
    intros b I0 R M here HM HF HV G11 G17 G28 C376 H0 H32.
    pose proof (bx_sp v C) as (Csp1 & Csp2 & Csp3 & Csp4). pose proof (bx_S v C) as (CS1 & CS2 & CS3).
    pose proof (bx_CP v C) as (CC1 & CC2 & CC3). pose proof (bx_W v C) as (CW1 & CW2 & CW3).
    pose proof (bx_ZP v C) as (CZ1 & CZ2 & CZ3).
    pose proof (bx_am v C) as (Am_C & Am_F & Am_N & Am_Z & Am_S & Am_P & Am_W & _).
    pose proof (fa_of_bounds (bc_sp v)) as (Fa1 & Fa2). unfold IB_SAVE in *.
    assert (S47 : S + 7176 <= 2 ^ 47) by (clear - Am_S; unfold amem_rng, SHB, HIGHMEM_LO in Am_S; lia).
    assert (W47 : W + WN <= 2 ^ 47) by (clear - Am_W CW1; unfold amem_rng, SHB, HIGHMEM_LO in Am_W; lia).
    assert (Z47 : ZP + 112 <= 2 ^ 47) by (clear - Am_Z; unfold amem_rng, SHB, HIGHMEM_LO in Am_Z; lia).
    assert (AmF : amem_rng FA 504) by (clear - Am_F Fa1 Fa2; unfold amem_rng in *; lia).
    assert (DSF : S + 7176 <= FA \/ FA + 504 <= S).
    { assert (P : forall x, S <= x < S + 7176 -> ~ (FA <= x < FA + (bc_sp v - FA))).
      { intros x Hx. pose proof (proj1 (proj2 (bx_d_sS v C x Hx))) as H. lia. }
      pose proof (ptw_iv S 7176 FA (bc_sp v - FA) ltac:(lia) ltac:(lia) P). lia. }
    pose proof (bx_d_SW v C) as DSW. pose proof (bx_d_ZS v C) as DZS.
    pose proof HF as (F2 & F8 & F9 & F23 & F3 & F4).
    pose proof (bm_fr _ _ _ _ HM) as Hfr.
    pose proof (bm_sh _ _ _ _ HM) as (_ & _ & ZS & _).
    pose proof (code_op_range here) as Rop.
    assert (Sh8 : cell s6a_segs M (shadow_of (S + 8)) 1 0)
      by (apply (shz0_cell s6a_segs M S 7176); [lia | lia | lia | exact ZS | lia]).
    destruct (ll_eob RNG M R FA S (code_op here) F9 G11
                ltac:(lia) ltac:(lia) CS3 ltac:(lia) H32 DSF Am_S AmF
                ltac:(fsl Hfr) Sh8 ltac:(fsl Hfr) ltac:(fsl Hfr)
                ltac:(intros x Hx; apply (bm_map_S _ _ _ _ HM); lia)
                (fp_frame472 v RNG FP C) (fp_S v RNG FP) (fp_shS v RNG FP C))
      as (R1 & MS1 & FR1).
    rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6BP.IbA_LenLit2p.len_k_eob b here H0 H32).
    pose proof (ibmem_sf v _ I0 M HM) as (Smode & Slast & Sws & Swh & Swp & Swin & Stabs & Sarrs).
    destruct (bm_zs _ _ _ _ HM) as ((ma & Cm) & _).
    exists R1, (wbytes M (zw (S + 8)) (Z_to_le_bytes 4 TYPE)), pcb_disp.
    split; [exact MS1|].
    split; [mfc|].
    split; [reflexivity|].
    split.
    { exists I0. apply (ibmem_sstore v b _ I0 M _ C HM).
      - intros x Hx; apply wbytes_grows, Hx.
      - hoc.
      - unfold ib_sfields. cbn [wset_s w_s iset_mode is_mode is_last is_wsize is_whave is_window].
        split; [cthru|]. split; [cthru|]. split; [cthru|]. split; [cthru|]. split; [cthru|]. split; [cellsthru|].
        split; [intros Hd; unfold TYPE, LEN in Hd; lia|].
        apply (ibarrs_same v (w_s (b_w b))); [reflexivity .. |]. arrs_w Sarrs.
      - exists ma. cthru.
      - reflexivity.
      - reflexivity.
      - reflexivity.
      - reflexivity. }
    cbn [b_w bset_w].
    split.
    { split; [unfold IBFIX; keepr; repeat split; assumption|]. split; [keepr; exact G17 | keepr; exact G28]. }
    split.
    { unfold IBVARS. cbv zeta. cbn [wset_s w_r]. keepr.
      destruct HV as (V25 & V21 & V24). split; [exact V25|]. split; [exact V21 | exact V24]. }
    cbn [wset_s w_r]. cthru.
  Qed.

  (** an invalid code: strm->msg, mode := BAD *)
  Lemma ll_arm_badA : forall (b : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.ibst) (I0 : Z) (R : bvmap 5 word) (M : word -> option byte) (here : Z),
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.IBMEM v b I0 M -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.IBFIXL v R -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_Sto6a.IBVARS3S (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b) R -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 11 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_op here) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 17 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (NF + 32) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 28 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw 2 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (FA + 376) 8 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_left (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b))) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_op here <> 0 -> Z.land (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_op here) 32 = 0 -> Z.land (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_op here) 64 <> 0 ->
    exists R' M' pc', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_DistPre.ls_E) M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw pc') M' OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.ib_arm_post v (match OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6BP.IbA_LenSym0p.len_k here b with OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.BOk _ _ b2 => OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.BOk bool true b2 | OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.BOut _ b2 => OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.BOut bool b2 end)
                     M R' M' pc'.
  Proof using C FP.
    intros b I0 R M here HM HF HV G11 G17 G28 C376 H0 H32 H64.
    pose proof (bx_sp v C) as (Csp1 & Csp2 & Csp3 & Csp4). pose proof (bx_S v C) as (CS1 & CS2 & CS3).
    pose proof (bx_CP v C) as (CC1 & CC2 & CC3). pose proof (bx_W v C) as (CW1 & CW2 & CW3).
    pose proof (bx_ZP v C) as (CZ1 & CZ2 & CZ3).
    pose proof (bx_am v C) as (Am_C & Am_F & Am_N & Am_Z & Am_S & Am_P & Am_W & _).
    pose proof (fa_of_bounds (bc_sp v)) as (Fa1 & Fa2). unfold IB_SAVE in *.
    assert (S47 : S + 7176 <= 2 ^ 47) by (clear - Am_S; unfold amem_rng, SHB, HIGHMEM_LO in Am_S; lia).
    assert (W47 : W + WN <= 2 ^ 47) by (clear - Am_W CW1; unfold amem_rng, SHB, HIGHMEM_LO in Am_W; lia).
    assert (Z47 : ZP + 112 <= 2 ^ 47) by (clear - Am_Z; unfold amem_rng, SHB, HIGHMEM_LO in Am_Z; lia).
    assert (AmF : amem_rng FA 504) by (clear - Am_F Fa1 Fa2; unfold amem_rng in *; lia).
    assert (DSF : S + 7176 <= FA \/ FA + 504 <= S).
    { assert (P : forall x, S <= x < S + 7176 -> ~ (FA <= x < FA + (bc_sp v - FA))).
      { intros x Hx. pose proof (proj1 (proj2 (bx_d_sS v C x Hx))) as H. lia. }
      pose proof (ptw_iv S 7176 FA (bc_sp v - FA) ltac:(lia) ltac:(lia) P). lia. }
    assert (DZF : ZP + 112 <= FA \/ FA + 504 <= ZP).
    { assert (P : forall x, ZP <= x < ZP + 112 -> ~ (FA <= x < FA + (bc_sp v - FA))).
      { intros x Hx. pose proof (proj1 (proj2 (bx_d_sZ v C x Hx))) as H. lia. }
      pose proof (ptw_iv ZP 112 FA (bc_sp v - FA) ltac:(lia) ltac:(lia) P). lia. }
    pose proof (bx_d_SW v C) as DSW. pose proof (bx_d_ZS v C) as DZS.
    pose proof HF as (F2 & F8 & F9 & F23 & F3 & F4).
    pose proof (bm_fr _ _ _ _ HM) as Hfr.
    pose proof (bm_sh _ _ _ _ HM) as (_ & _ & ZS & ZZ & _).
    pose proof (code_op_range here) as Rop.
    assert (Sh8 : cell s6a_segs M (shadow_of (S + 8)) 1 0)
      by (apply (shz0_cell s6a_segs M S 7176); [lia | lia | lia | exact ZS | lia]).
    assert (ShZ : cell s6a_segs M (shadow_of (ZP + 48)) 1 0)
      by (apply (shz0_cell s6a_segs M ZP 112); [lia | lia | lia | exact ZZ | lia]).
    destruct (ll_bad RNG M R FA S ZP (code_op here) F9 G11
                ltac:(lia) ltac:(lia) CS3 ltac:(lia) CZ3
                ltac:(lia) H32 H64 DSF DZS DZF Am_S Am_Z AmF ltac:(fsl Hfr) ShZ
                ltac:(fsl Hfr) ltac:(fsl Hfr) Sh8 ltac:(fsl Hfr) ltac:(fsl Hfr)
                ltac:(intros x Hx; apply (bm_map_Z _ _ _ _ HM); lia)
                ltac:(intros x Hx; apply (bm_map_S _ _ _ _ HM); lia)
                (fp_frame472 v RNG FP C) (fp_S v RNG FP) (fp_shS v RNG FP C) (fp_ZP v RNG FP) (fp_shZP v RNG FP C))
      as (R1 & MS1 & FR1).
    rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6BP.IbA_LenLit2p.len_k_bad b here H0 H32 H64).
    pose proof (ibmem_sf v _ I0 M HM) as (Smode & Slast & Sws & Swh & Swp & Swin & Stabs & Sarrs).
    pose proof (bx_d_ZW v C) as DZW.
    exists R1, (wbytes (wbytes M (zw (ZP + 48)) (Z_to_le_bytes 8 AddrAU.d_infback____str__9)) (zw (S + 8))
                       (Z_to_le_bytes 4 BAD)),
      pcb_disp.
    split; [exact MS1|].
    split; [mfc|].
    split; [reflexivity|].
    split.
    { exists I0. apply (ibmem_sstore v b _ I0 M _ C HM).
      - intros x Hx; apply wbytes_grows, wbytes_grows, Hx.
      - hoc.
      - unfold ib_sfields.
        cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6BP.IbA_LenLit2p.ll_badw wset_s wset_c w_s iset_mode is_mode is_last is_wsize is_whave is_window].
        split; [cthru|]. split; [cthru|]. split; [cthru|]. split; [cthru|]. split; [cthru|]. split; [cellsthru|].
        split; [intros Hd; unfold BAD, LEN in Hd; lia|].
        apply (ibarrs_same v (w_s (b_w b))); [reflexivity .. |]. arrs_w Sarrs.
      - exists AddrAU.d_infback____str__9. cthru.
      - reflexivity.
      - reflexivity.
      - reflexivity.
      - reflexivity. }
    cbn [b_w bset_w].
    split.
    { split; [unfold IBFIX; keepr; repeat split; assumption|]. split; [keepr; exact G17 | keepr; exact G28]. }
    split.
    { unfold IBVARS. cbv zeta. cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6BP.IbA_LenLit2p.ll_badw wset_s wset_c w_r]. keepr.
      destruct HV as (V25 & V21 & V24). split; [exact V25|]. split; [exact V21 | exact V24]. }
    cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6BP.IbA_LenLit2p.ll_badw wset_s wset_c w_r]. cthru.
  Qed.
End Lit.
End FXG.
