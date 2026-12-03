(*            (shared C5               , rules                ):                                ,                 11-15 text                             (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* DRAFT of the both twin (b3, seat of             ): NOT BUILT, NOT REVIEWED. Made by                   from the ASan template                   (md5         ) with the patch list                             (20 patches). TYPE's join composed over the both switch lemmas: type_join is RE-STATED (x17 = NF + 32, x28 = 2 and left's cell FA + 376 at the entry where the template has x26 = in() and x19 = left; left's cell FA + 376 in the conclusion); each case's memory has no spill of left (no ibmem_f400); the fixed case's return leg reloads a7 from frame 472 on the memory after inflate_fixed; ibmem_sstore_cs carries put's exact cell. ib_rd_sw_rd, ibmem_sstore_cs and ret_ok_ty_fr keep their statements. The header's words are the template's and STALE. *)
(* ZIB_A, arm group Type (g-residue,           ): TYPE's join on the dsl ASan image: from the switch, with the
   walk state w1 after NEEDBITS(3) (last = 0, bits >= 3), to the head with back_type_am's result (J6BP/IbA_Typep's
   type_joinA): the four cases' stores (last, the mode; the fixed tables; strm->msg), and the memory relation for the
   new state through IbMem6a.ibmem_gen3.
   zlib 1.4 (unit-d           ): the switch is + 0x998 and every case ends at pcb_disp after the head's spill of left
   to FA + 392 (IbA_Type1a's type_sw_* lemmas). s6 holds put across the case (`mv s6,a2`) and is strm again at the
   end (`ld s6,264(s1)`), so the entry takes IBFIXL (not IBFIX), s10 = in() and a2 = W + put. The fixed case calls
   inflate_fixed (LibA/InflFixedA.inflate_fixed_run): its ra slot in the callees' stack is the one store outside the
   state block, so its memory relation goes through ibmem_sstore_cs below (a store chain inside the state block and
   the callees' stack). 1.3.1 stored the fixed tables inline. *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require StackA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowE1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowSym.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S Require Import InflMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require ZArmsGen.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LibA Require Import InflFixedA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbLib6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbRt6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbMem6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbIn6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_Type1a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_Type2a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_Type3a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_Typea.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

(* outside the section, so the later TYPE files keep them *)
Ltac cellsthru :=
  lazymatch goal with
  | |- cells _ (wbytes _ (zw _) _) _ _ _ _ _ =>
      apply cells_write_other; [cellsthru | ..]; rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ]; lia
  | |- cells _ _ _ _ _ _ _ => assumption
  end.

(* the join's side goals: a frame slot; the frame of a store chain; the stores' footprint outside the state block and
   strm->msg *)
Ltac tj_fs := eapply ib_fslot; [eassumption | unfold ib_fslots; cbn [In]; repeat (first [left; reflexivity | right])].
Ltac tj_zl := cbn [Z.of_nat Pos.of_succ_nat Pos.succ]; lia.
(* reflexivity first: lia on the main goal M x = M x fails only after a search over the whole context *)
Ltac tj_ho := intros ? ? ?; rewrite !wbytes_inside; rewrite ?length_Z_to_le_bytes; first [reflexivity | tj_zl].
Ltac tj_mf :=
  split; [intros ? ?; repeat apply wbytes_grows; assumption|];
  intros ? ? ? ? ? ? ? ? ?; rewrite !wbytes_inside; rewrite ?length_Z_to_le_bytes; first [reflexivity | tj_zl].

(* a layout disjunction hidden from lia (each one doubles every lia call's work); the fixed case shows each bullet
   only the ones it needs *)
Definition hd4 (P : Prop) : Prop := P.
Local Ltac hide4 H := let T := type of H in change (hd4 T) in H.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

(* inflate_fixed's return address (zlib 1.4: `jal inflate_fixed` at + 0x9d4) *)
Lemma ret_ok_ty_fr : ret_ok (zw ty_fr).
Proof. unfold ret_ok, ty_fr. vm_compute. reflexivity. Qed.

Section Join.
  Variable v : ibcv.
  Hypothesis C : ibctx v.
  Variable RNG : footprint.
  Hypothesis FP : IBFP v RNG.
  Local Abbreviation FA := (fa_of (bc_sp v)).
  Local Abbreviation S := (bc_S v).
  Local Abbreviation ZP := (bc_ZP v).

  (* every range ib_rd_sw names is one ib_rd names (the frame and strm's parts are narrower) *)
  Lemma ib_rd_sw_rd : forall a n, ib_rd_sw v a n -> ib_rd v a n.
  Proof.
    intros a n H. unfold ib_rd_sw, ib_rd in *.
    destruct H as [H|[[]|[H|[[]|[H|[[]|H]]]]]].
    - left. lia.
    - right; right; left. lia.
    - right; right; right; right; left. lia.
    - right; right; right; right; right; right. exact H.
  Qed.

  (** IbMem6a.ibmem_sstore with the callees' stack allowed to change too (TYPE's call of inflate_fixed stores its
      return address there); strm->msg is not written *)
  Lemma ibmem_sstore_cs : forall (b : ibst) (w' : iw) (I0 : Z) (M M' : word -> option byte),
    IBMEM v b I0 M ->
    (forall x : word, M x <> None -> M' x <> None) ->
    (forall x : word, ~ (S <= bv_unsigned x < S + 7176) -> ~ (bc_CSP v - IB_CSTK <= bv_unsigned x < bc_CSP v) ->
       M' x = M x) ->
    ib_sfields v (w_s w') M' -> (exists ma, cell s6a_segs M' (ZP + 48) 8 ma) ->
    ir_put (w_r w') = ir_put (w_r (b_w b)) -> ir_next (w_r w') = ir_next (w_r (b_w b)) ->
    ir_have (w_r w') = ir_have (w_r (b_w b)) -> ic_input (w_c w') = ic_input (w_c (b_w b)) ->
    IBMEM v (bset_w b w') I0 M'.
  Proof using C.
    intros b w' I0 M M' HM HG HO SF Cmsg Ep En Eh Ei.
    pose proof (bx_S v C) as (CS1 & CS2 & CS3). pose proof (bx_ZP v C) as (CZ1 & CZ2 & CZ3).
    pose proof (bx_CP v C) as (CC1 & CC2 & CC3). pose proof (bx_NF v C) as (CNF1 & CNF2 & CNF3).
    pose proof (bx_INP v C) as (CI1 & CI2 & CI3). pose proof (bx_NIN v C) as (CN1 & CN2 & CN3 & _).
    pose proof (bx_CSP v C) as (CC'1 & CC'2 & CC'3).
    pose proof (bx_sp v C) as (Csp1 & Csp2 & Csp3 & Csp4).
    pose proof (fa_of_bounds (bc_sp v)) as (Fa1 & Fa2). unfold IB_SAVE in Fa1, Fa2, Csp1.
    pose proof (bx_am v C) as (Am_C & Am_F & Am_N & Am_Z & Am_S & _).
    pose proof (bx_d_fC v C) as DfC. pose proof (bx_d_NC v C) as DNC.
    assert (HCL : 0 < IB_CSTK) by (unfold IB_CSTK; lia).
    unfold IB_NFR in *.
    assert (HA : agree_out [(S, 7176); (bc_CSP v - IB_CSTK, IB_CSTK)] M M').
    { intros x Hx. apply HO; intros Hin; apply Hx; cbn [in_franges]; lia. }
    assert (DjF : forall a n, (forall x, a <= x < a + n -> ~ (S <= x < S + 7176) /\ ~ (bc_CSP v - IB_CSTK <= x < bc_CSP v)) ->
                    disj_franges [(S, 7176); (bc_CSP v - IB_CSTK, IB_CSTK)] a n).
    { intros a n H x Hx Hin. cbn [in_franges] in Hin. destruct (H x Hx) as (H1 & H2). lia. }
    change (bset_w b w') with (mkB w' (b_i b) (b_o b)).
    apply (ibmem_gen3 v b w' (b_i b) I0 I0 M M' _ C HM HA HG).
    - apply (mem_inv_agree _ M M' HA); [| exact (bm_inv _ _ _ _ HM)].
      intros x Hx. cbn [in_franges] in Hx. destruct Hx as [Hx|[Hx|[]]];
        [apply (bm_map_S _ _ _ _ HM) | apply (bm_map_cs _ _ _ _ HM)]; lia.
    - intros a n H x Hx Hin. cbn [in_franges] in Hin. destruct Hin as [Hin|[Hin|[]]].
      + apply (ib_rd_sw_S v C 0 7176 a n ltac:(lia) ltac:(lia) H x Hx). cbn [in_franges]. left. lia.
      + apply (ib_rd_cstk v C a n (ib_rd_sw_rd a n H) x Hx). unfold StackA.stk_out. cbn [in_franges]. left. exact Hin.
    - pose proof (bm_sh _ _ _ _ HM) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Stk).
      eapply stk_shz0_agree; [exact HA | | exact Stk].
      intros y Hy Hin. cbn [in_franges] in Hin. destruct Hin as [Hin|[Hin|[]]].
      + apply (no_shadow_in S 7176 (bc_CSP v - IB_CSTK) IB_CSTK y Am_S Am_C HCL); [lia | exact Hy].
      + apply (no_shadow_in (bc_CSP v - IB_CSTK) IB_CSTK (bc_CSP v - IB_CSTK) IB_CSTK y Am_C Am_C HCL);
          [lia | exact Hy].
    - exact SF.
    - (* BOTH (b3): put's exact frame cell FA + 328 *)
      rewrite Ep.
      eapply cell_agree_out; [exact HA | | lia | cbn [Z.of_nat Pos.of_succ_nat Pos.succ]; lia
                             | exact (bm_put _ _ _ _ HM)].
      apply DjF. intros x Hx. cbn [Z.of_nat Pos.of_succ_nat Pos.succ] in Hx.
      split; [exact (fun H => proj1 (proj2 (bx_d_sS v C x H)) ltac:(lia)) | lia].
    - rewrite En. eapply cell_agree_out; [exact HA | | lia | cbn [Z.of_nat Pos.of_succ_nat Pos.succ]; lia
                                         | exact (bm_next _ _ _ _ HM)].
      apply DjF. intros x Hx. cbn [Z.of_nat Pos.of_succ_nat Pos.succ] in Hx.
      split; [exact (fun H => proj2 (proj2 (bx_d_sS v C x H)) ltac:(unfold IB_NFR; lia)) | lia].
    - rewrite En, Eh, Ei. pose proof (bm_in _ _ _ _ HM) as Cin. pose proof (bm_inrng _ _ _ _ HM) as (Hh0 & Hr).
      pose proof (bx_d_IS v C). pose proof (bx_d_NS v C).
      destruct Hr as [Hr | [Hr | Hr]].
      + intros i Hi. rewrite Hr in Hi. lia.
      + eapply cells_agree_out; [exact HA | | lia | lia | lia | exact Cin].
        apply DjF. intros x Hx. split; [lia | exact (proj1 (bx_d_sN v C x ltac:(lia)))].
      + eapply cells_agree_out; [exact HA | | lia | lia | lia | exact Cin].
        apply DjF. intros x Hx. split; [lia | exact (proj1 (bx_d_sI v C x ltac:(lia)))].
    - rewrite En, Eh. exact (bm_inrng _ _ _ _ HM).
    - destruct (bm_ctx _ _ _ _ HM) as (_ & C8 & _). pose proof (bx_d_SC v C).
      eapply cell_agree_out; [exact HA | | lia | cbn [Z.of_nat Pos.of_succ_nat Pos.succ]; lia | exact C8].
      apply DjF. intros x Hx. cbn [Z.of_nat Pos.of_succ_nat Pos.succ] in Hx.
      split; [lia | exact (proj1 (bx_d_sC v C x ltac:(lia)))].
    - destruct (bm_ctx _ _ _ _ HM) as (_ & _ & C12 & _). pose proof (bx_d_SC v C).
      eapply cell_agree_out; [exact HA | | lia | cbn [Z.of_nat Pos.of_succ_nat Pos.succ]; lia | exact C12].
      apply DjF. intros x Hx. cbn [Z.of_nat Pos.of_succ_nat Pos.succ] in Hx.
      split; [lia | exact (proj1 (bx_d_sC v C x ltac:(lia)))].
    - intros Hs. destruct (bm_inp _ _ _ _ HM Hs) as (Hz & Hc). split; [exact Hz|].
      pose proof (bx_d_IS v C).
      eapply cells_agree_out; [exact HA | | lia | lia | lia | exact Hc].
      apply DjF. intros x Hx. split; [lia | exact (proj1 (bx_d_sI v C x ltac:(lia)))].
    - exact Cmsg.
  Qed.

  (* everything the join's memory relation needs from the old IBMEM, for a store chain inside the state block (and
     strm->msg, and for the fixed case the callees' stack): the other IBMEM cells, by cell_write_other *)
  Lemma type_join : forall (b : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.ibst) (w1 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iw) (I0 : Z) (R : bvmap 5 word) (M : word -> option byte),
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.IBMEM v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.bset_w b w1) I0 M -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.IBFIXL v R -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 17 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.bc_NF v + 32) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 28 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw 2 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (FA + 376) 8 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_left (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r w1)) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.IBVARS v w1 R ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_last (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_s w1) = 0 -> 3 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_bits (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r w1) < 64 -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_hold (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r w1) < 2 ^ 64 ->
    0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_left (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r w1) < 2 ^ 63 -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_put (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r w1) <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.bc_WN v ->
    forall w' : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iw,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_c w' = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_Type3a.type_post_c ((OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_hold (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r w1) / 2) mod 4) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_c w1) ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_s w' = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_Type3a.type_post_s ((OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_hold (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r w1) / 2) mod 4) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iset_last (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_s w1) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_hold (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r w1) mod 2)) ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_hold (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r w') = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_hold (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r w1) / 8 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_bits (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r w') = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_bits (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r w1) - 3 ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_next (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r w') = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_next (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r w1) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_have (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r w') = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_have (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r w1) ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_put (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r w') = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_put (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r w1) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_left (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r w') = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_left (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r w1) ->
    exists R' M', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_Type1a.ty_sw) M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.pcb_disp) M' OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.ib_mframe v M M' /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.IBMEM v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.bset_w b w') I0 M' /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.IBHEAD v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.bset_w b w')) R'
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.IBVARS v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.bset_w b w')) R' /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M' (FA + 376) 8 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_left (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.bset_w b w')))).
  Proof using C FP.
    intros b w1 I0 R M HM HF H17 H28 CL HV Hl Hb Hh Hlf Hput w' Ec Es Eh Eb En Ehv Ep Elf.
    pose proof (bx_sp v C) as (Csp1 & Csp2 & Csp3 & Csp4). pose proof (bx_S v C) as (CS1 & CS2 & CS3).
    pose proof (bx_ZP v C) as (CZ1 & CZ2 & CZ3). pose proof (bx_W v C) as (CW1 & CW2 & CW3).
    pose proof (bx_CSP v C) as (CC'1 & CC'2 & CC'3). pose proof (bx_CShi v C) as CShi.
    pose proof (bx_am v C) as (Am_C & Am_F & Am_N & Am_Z & Am_S & _).
    pose proof (fa_of_bounds (bc_sp v)) as (Fa1 & Fa2). unfold IB_SAVE in *.
    pose proof (bx_d_SW v C) as DSW. pose proof (bx_d_ZS v C) as DZS.
    unfold IB_CSTK in CC'1, CShi.
    assert (S47 : S + 7176 <= 2 ^ 47) by (clear - Am_S; unfold amem_rng, SHB, HIGHMEM_LO in Am_S; lia).
    assert (Z47 : ZP + 112 <= 2 ^ 47) by (clear - Am_Z; unfold amem_rng, SHB, HIGHMEM_LO in Am_Z; lia).
    assert (DS : S + 7176 <= FA \/ FA + 504 <= S).
    { assert (P : forall x, S <= x < S + 7176 -> ~ (FA <= x < FA + (bc_sp v - FA))).
      { intros x Hx. pose proof (proj1 (proj2 (bx_d_sS v C x Hx))) as H. lia. }
      pose proof (ptw_iv S 7176 FA (bc_sp v - FA) ltac:(lia) ltac:(lia) P). lia. }
    assert (DZF : ZP + 112 <= FA \/ FA + 504 <= ZP).
    { assert (P : forall x, ZP <= x < ZP + 112 -> ~ (FA <= x < FA + (bc_sp v - FA))).
      { intros x Hx. pose proof (proj1 (proj2 (bx_d_sZ v C x Hx))) as H. lia. }
      pose proof (ptw_iv ZP 112 FA (bc_sp v - FA) ltac:(lia) ltac:(lia) P). lia. }
    (* the state block, strm and the window apart from the callees' stack (the fixed case's ra slot) *)
    assert (DSc : S + 7176 <= bc_CSP v - 16384 \/ bc_CSP v <= S).
    { assert (P : forall x, S <= x < S + 7176 -> ~ (bc_CSP v - 16384 <= x < bc_CSP v - 16384 + 16384)).
      { intros x Hx. pose proof (proj1 (bx_d_sS v C x Hx)) as H. unfold IB_CSTK in H. lia. }
      pose proof (ptw_iv S 7176 (bc_CSP v - 16384) 16384 ltac:(lia) ltac:(lia) P). lia. }
    assert (DZc : ZP + 112 <= bc_CSP v - 16384 \/ bc_CSP v <= ZP).
    { assert (P : forall x, ZP <= x < ZP + 112 -> ~ (bc_CSP v - 16384 <= x < bc_CSP v - 16384 + 16384)).
      { intros x Hx. pose proof (proj1 (bx_d_sZ v C x Hx)) as H. unfold IB_CSTK in H. lia. }
      pose proof (ptw_iv ZP 112 (bc_CSP v - 16384) 16384 ltac:(lia) ltac:(lia) P). lia. }
    assert (DWc : bc_W v + bc_WN v <= bc_CSP v - 16384 \/ bc_CSP v <= bc_W v).
    { assert (P : forall x, bc_W v <= x < bc_W v + bc_WN v -> ~ (bc_CSP v - 16384 <= x < bc_CSP v - 16384 + 16384)).
      { intros x Hx. pose proof (proj1 (bx_d_sW v C x Hx)) as H. unfold IB_CSTK in H. lia. }
      pose proof (ptw_iv (bc_W v) (bc_WN v) (bc_CSP v - 16384) 16384 ltac:(lia) ltac:(lia) P). lia. }
    pose proof (bx_d_fC v C) as DfC. unfold IB_CSTK in DfC.
    (* only the fixed case needs these four; hidden from every other lia *)
    let hide H := (let T := type of H in change (hd4 T) in H) in hide DSc; hide DZc; hide DWc; hide DfC.
    destruct HF as (F2 & F8 & F9 & F23 & F3 & F4). destruct HV as (V25 & V21 & V24).
    pose proof (bm_fr _ _ _ _ HM) as Hfr.
    pose proof (bm_sh _ _ _ _ HM) as (G1 & G2 & ZS & ZZ & _).
    assert (Sh12 : cell s6a_segs M (shadow_of (S + 12)) 1 0) by (apply (shz0_cell s6a_segs M S 7176); [lia | lia | lia | exact ZS | lia]).
    assert (Sh8 : cell s6a_segs M (shadow_of (S + 8)) 1 0) by (apply (shz0_cell s6a_segs M S 7176); [lia | lia | lia | exact ZS | lia]).
    assert (WS : forall x : word, S + 8 <= bv_unsigned x < S + 16 -> M x <> None) by (intros x Hx; apply (bm_map_S _ _ _ _ HM); lia).
    pose proof (bx_NF v C) as (CNF1 & CNF2 & CNF3).
    pose proof (ibmem_sf v _ I0 M HM) as SF0. cbn [b_w bset_w] in SF0.
    destruct SF0 as (Smode & Slast & Sws & Swh & Swp & Swin & Stabs & Sarrs).
    destruct (bm_zs _ _ _ _ HM) as ((ma & Cm) & _).
    pose proof (fp_frame472 v RNG FP C) as Rf. pose proof (fp_S v RNG FP) as Rs. pose proof (fp_shS v RNG FP C) as Rsh.
    set (hold := ir_hold (w_r w1)) in *. set (bits := ir_bits (w_r w1)) in *. set (left := ir_left (w_r w1)) in *.
    assert (Ht : (hold / 2) mod 4 = 0 \/ (hold / 2) mod 4 = 1 \/ (hold / 2) mod 4 = 2 \/ (hold / 2) mod 4 = 3)
      by (pose proof (Z.mod_pos_bound (hold / 2) 4 ltac:(lia)); lia).
    (* the post common to the four cases, once the memory relation holds *)
    assert (POST : forall R' M', mstepsF s6a_segs RNG (mkst R (zw ty_sw) M s6a_rom) (mkst R' (zw pcb_disp) M' s6a_rom) ->
              getr R' 25 = zw (hold / 2 ^ 3) -> getr R' 21 = zw (bits - 3) ->
              getr R' 17 = zw (bc_NF v + 32) -> getr R' 28 = zw 2 ->
              (forall q, reg_in q [1; 10; 11; 12; 13; 14; 17; 21; 25; 28]%bv = false -> getr R' q = getr R q) ->
              ib_mframe v M M' -> IBMEM v (bset_w b w') I0 M' -> cell s6a_segs M' (FA + 376) 8 left ->
              exists R'' M'', mstepsF s6a_segs RNG (mkst R (zw ty_sw) M s6a_rom) (mkst R'' (zw pcb_disp) M'' s6a_rom)
                /\ ib_mframe v M M'' /\ IBMEM v (bset_w b w') I0 M'' /\ IBHEAD v (b_w (bset_w b w')) R''
                /\ IBVARS v (b_w (bset_w b w')) R''
                /\ cell s6a_segs M'' (FA + 376) 8 (ir_left (w_r (b_w (bset_w b w'))))).
    { intros R' M' MS R25 R21 R17 R28 FR MF HM' CL'. exists R', M'. split; [exact MS|]. split; [exact MF|].
      split; [exact HM'|]. cbn [b_w bset_w]. rewrite Elf.
      split; [|split; [| exact CL']].
      - unfold IBHEAD, IBFIX. rewrite R17, R28. rewrite !FR by reflexivity.
        repeat split; first [assumption | reflexivity].
      - unfold IBVARS. cbv zeta. rewrite Eh, Eb, Ehv. split; [exact R25|]. split; [exact R21|].
        rewrite FR by reflexivity; exact V24. }
    pose proof (bx_d_ZW v C) as DZW.
    destruct Ht as [T0 | [T1 | [T2 | T3]]].
    - (* STORED *)
      destruct (type_sw_stored M R FA S hold bits RNG F9 V25 V21 H28
                  ltac:(lia) ltac:(lia) CS3 Hh ltac:(lia) DS Am_S
                  ltac:(tj_fs) ltac:(tj_fs) Sh12 ltac:(tj_fs) ltac:(tj_fs) Sh8 ltac:(tj_fs) WS Rf Rs Rsh
                  T0 ltac:(tj_fs))
        as (R' & MS & R25 & R21 & FR).
      apply (POST R' _ MS R25 R21).
      + rewrite FR by reflexivity. exact H17.
      + rewrite FR by reflexivity. exact H28.
      + intros q Hq. apply FR. eapply reg_in_sub; [| exact Hq]. reflexivity.
      + unfold ty_mem. tj_mf.
      + unfold ty_mem.
        apply (ibmem_sstore v (bset_w b w1) w' I0 M _ C HM).
        * intros x Hx; repeat apply wbytes_grows; exact Hx.
        * tj_ho.
        * rewrite Es, T0. cbn [type_post_s Z.eqb Pos.eqb]. unfold ib_sfields.
          cbn [iset_mode iset_last is_mode is_last is_wsize is_whave is_window].
          split; [cthru|].
          split; [cthru|].
          split; [cthru|]. split; [cthru|]. split; [cthru|]. split; [cellsthru|].
          split; [intros Hd; unfold STORED, LEN in Hd; lia|].
          apply (ibarrs_same v (w_s w1)); [reflexivity .. |]. arrs_w Sarrs.
        * exists ma. cthru.
        * exact Ep.
        * exact En.
        * exact Ehv.
        * rewrite Ec, T0. reflexivity.
      + unfold ty_mem. cthru.
    - (* fixed tables: to inflate_fixed, its run, back to the dispatch. Every layout disjunction is hidden here;
         each bullet shows the ones it needs *)
      hide4 DS. hide4 DZF. hide4 DSW. hide4 DZS. hide4 DZW.
      destruct (type_sw_fixed_call M R FA S hold bits RNG F9 V25 V21 H28
                  ltac:(lia) ltac:(lia) CS3 Hh ltac:(lia) DS Am_S
                  ltac:(tj_fs) ltac:(tj_fs) Sh12 ltac:(tj_fs) ltac:(tj_fs) Sh8 ltac:(tj_fs) WS Rf Rs Rsh
                  T1 ltac:(tj_fs))
        as (R1 & MS1 & R1_10 & R1_1 & FR1).
      set (M1 := wbytes M (zw (S + 12)) (Z_to_le_bytes 4 (hold mod 2))) in MS1.
      assert (S8 : S mod 8 = 0) by (clear - CS3; Z.div_mod_to_equations; lia).
      pose proof (shadow_of_range (S + 120) ltac:(lia)) as R120. pose proof (shadow_of_range (S + 128) ltac:(lia)) as R128.
      pose proof (shadow_of_range (S + 136) ltac:(lia)) as R136. pose proof (shadow_of_range (S + 8) ltac:(lia)) as R8.
      pose proof (LayoutA.shadow_apart_or S 7176 S 7176 (S + 120) Am_S Am_S ltac:(lia)) as A120.
      pose proof (LayoutA.shadow_apart_or S 7176 S 7176 (S + 128) Am_S Am_S ltac:(lia)) as A128.
      pose proof (LayoutA.shadow_apart_or S 7176 S 7176 (S + 136) Am_S Am_S ltac:(lia)) as A136.
      pose proof (LayoutA.shadow_apart_or S 7176 S 7176 (S + 8) Am_S Am_S ltac:(lia)) as A8.
      unfold SHB in R120, R128, R136, R8.
      hide4 A120. hide4 A128. hide4 A136. hide4 A8.
      (* a shadow byte of the state block lies below HighMem, so below the callees' stack *)
      assert (SHI : forall x, 0 <= x < 2 ^ 47 -> shadow_of x < HIGHMEM_LO).
      { intros x Hx. unfold shadow_of, SHB, HIGHMEM_LO. rewrite Z.shiftr_div_pow2 by lia.
        assert (x / 2 ^ 3 < 2 ^ 44) by (apply Z.div_lt_upper_bound; lia). lia. }
      pose proof (SHI (S + 8) ltac:(lia)) as Q8. pose proof (SHI (S + 144) ltac:(lia)) as Q144.
      unfold HIGHMEM_LO in Q8, Q144, CShi.
      assert (E144 : shadow_of (S + 144) = shadow_of (S + 120) + 3).
      { unfold shadow_of. rewrite !Z.shiftr_div_pow2 by lia.
        replace (S + 144) with (S + 120 + 3 * 2 ^ 3) by lia. rewrite Z.div_add by lia. lia. }
      assert (E120 : (S + 120) / 2 ^ 3 = S / 2 ^ 3 + 15).
      { replace (S + 120) with (S + 15 * 2 ^ 3) by lia. rewrite Z.div_add by lia. reflexivity. }
      assert (CG1 : cell s6a_segs M1 A_SHGOT 8 A_SHVAR).
      { pose proof (bx_o_S v C) as OS. unfold M1.
        apply cell_write_other; [exact G1 | ..]; rewrite ?length_Z_to_le_bytes; unfold A_SHGOT, A_SHVAR in *; lia. }
      assert (CV1 : cell s6a_segs M1 A_SHVAR 8 SHB).
      { pose proof (bx_o_S v C) as OS. unfold M1.
        apply cell_write_other; [exact G2 | ..]; rewrite ?length_Z_to_le_bytes; unfold A_SHVAR in *; lia. }
      assert (Z120 : cell s6a_segs M1 (shadow_of (S + 120)) 1 0).
      { unfold hd4 in A120. unfold M1.
        apply cell_write_other; [apply (shz0_cell s6a_segs M S 7176); [lia | lia | lia | exact ZS | lia] | ..];
          rewrite ?length_Z_to_le_bytes; lia. }
      assert (Z128 : cell s6a_segs M1 (shadow_of (S + 128)) 1 0).
      { unfold hd4 in A128. unfold M1.
        apply cell_write_other; [apply (shz0_cell s6a_segs M S 7176); [lia | lia | lia | exact ZS | lia] | ..];
          rewrite ?length_Z_to_le_bytes; lia. }
      assert (Z136 : cell s6a_segs M1 (shadow_of (S + 136)) 1 0).
      { unfold hd4 in A136. unfold M1.
        apply cell_write_other; [apply (shz0_cell s6a_segs M S 7176); [lia | lia | lia | exact ZS | lia] | ..];
          rewrite ?length_Z_to_le_bytes; lia. }
      assert (WCS1 : forall x : word, bc_CSP v - 8 <= bv_unsigned x < bc_CSP v -> M1 x <> None).
      { intros x Hx. unfold M1. apply wbytes_grows, (bm_map_cs _ _ _ _ HM). unfold IB_CSTK. lia. }
      assert (WS1 : forall x : word, S + 120 <= bv_unsigned x < S + 144 -> M1 x <> None).
      { intros x Hx. unfold M1. apply wbytes_grows, (bm_map_S _ _ _ _ HM). lia. }
      assert (Rcs : rng RNG (bc_CSP v - 16) 16).
      { apply (rng_sub RNG (bc_CSP v - IB_CSTK) IB_CSTK); [exact (fp_cstk v RNG FP) | unfold IB_CSTK; lia | lia]. }
      assert (Rs120 : rng RNG (S + 120) 24) by (apply (rng_sub RNG S 7176); [exact Rs | lia | lia]).
      assert (Rsh120 : rng RNG ((S + 120) / 2 ^ 3 + 2147450880) 3).
      { apply (rng_sub RNG (S / 2 ^ 3 + 2147450880) 897); [exact Rsh | rewrite E120; lia | rewrite E120; lia]. }
      destruct (inflate_fixed_run RNG M1 R1 (bc_CSP v) S (zw ty_fr) R1_10 R1_1 ret_ok_ty_fr
                  ltac:(rewrite FR1 by reflexivity; exact F2) ltac:(lia) S8 ltac:(lia) ltac:(lia) CC'3
                  CG1 CV1 Z120 Z128 Z136 ltac:(unfold hd4 in DSc; lia) ltac:(lia) ltac:(unfold hd4 in A120; lia)
                  WCS1 WS1 Rcs Rs120 (fp_img v RNG FP) Rsh120)
        as (R2 & MS2 & FR2).
      set (M2 := infl_fixed_mem M1 (bc_CSP v) (zw ty_fr) S) in MS2.
      (* BOTH (b3): the return leg reads frame 472 (the address of next), 384 and 392 on the memory after the call;
         left's cell FA + 376 goes across the call's stores too *)
      assert (C384 : cell s6a_segs M (FA + 384) 8 (shadow_of (S + 8))) by tj_fs.
      assert (C392 : cell s6a_segs M (FA + 392) 8 (S + 8)) by tj_fs.
      assert (C472 : cell s6a_segs M (FA + 472) 8 (bc_NF v + 32)) by tj_fs.
      assert (C384b : cell s6a_segs M2 (FA + 384) 8 (shadow_of (S + 8)))
        by (unfold hd4 in DS, DfC; unfold M2, infl_fixed_mem, M1; cthru).
      assert (C392b : cell s6a_segs M2 (FA + 392) 8 (S + 8))
        by (unfold hd4 in DS, DfC; unfold M2, infl_fixed_mem, M1; cthru).
      assert (C472b : cell s6a_segs M2 (FA + 472) 8 (bc_NF v + 32))
        by (unfold hd4 in DS, DfC; unfold M2, infl_fixed_mem, M1; cthru).
      assert (CLb : cell s6a_segs M2 (FA + 376) 8 left)
        by (unfold hd4 in DS, DfC; unfold M2, infl_fixed_mem, M1; cthru).
      assert (Sh8b : cell s6a_segs M2 (shadow_of (S + 8)) 1 0)
        by (unfold hd4 in A8; unfold M2, infl_fixed_mem, M1; cthru).
      assert (WS2 : forall x : word, S + 8 <= bv_unsigned x < S + 12 -> M2 x <> None).
      { intros x Hx. unfold M2, infl_fixed_mem, M1. repeat apply wbytes_grows. apply (bm_map_S _ _ _ _ HM). lia. }
      destruct (type_sw_fixed_ret RNG M2 R2 FA S hold bits (bc_NF v + 32)
                  ltac:(rewrite FR2, FR1 by reflexivity; exact F9) ltac:(rewrite FR2, FR1 by reflexivity; exact V25)
                  ltac:(rewrite FR2, FR1 by reflexivity; exact V21)
                  ltac:(lia) ltac:(lia) Hh ltac:(lia) ltac:(try unfold IB_NFR in *; lia) DS Am_S
                  C472b C384b Sh8b C392b WS2 Rf Rs Rsh)
        as (R3 & MS3 & R25 & R21 & R17 & R28 & FR3).
      apply (POST R3 _ (mstepsF_trans s6a_segs RNG _ _ _ MS1 (mstepsF_trans s6a_segs RNG _ _ _ MS2 MS3))
                R25 R21 R17 R28).
      + intros q Hq.
        rewrite FR3 by (eapply reg_in_sub; [| exact Hq]; reflexivity).
        rewrite FR2 by (eapply reg_in_sub; [| exact Hq]; reflexivity).
        apply FR1. eapply reg_in_sub; [| exact Hq]. reflexivity.
      + split; [intros x Hx; unfold M2, infl_fixed_mem, M1; repeat apply wbytes_grows; exact Hx|].
        intros x X1 X2 X3 X4 X5 X6 X7 X8. unfold IB_CSTK in X3. unfold M2, infl_fixed_mem, M1.
        rewrite !wbytes_inside; rewrite ?length_Z_to_le_bytes; first [reflexivity | tj_zl].
      + apply (ibmem_sstore_cs (bset_w b w1) w' I0 M _ HM).
        * intros x Hx. unfold M2, infl_fixed_mem, M1. repeat apply wbytes_grows. exact Hx.
        * intros x HxS HxC. unfold IB_CSTK in HxC. unfold M2, infl_fixed_mem, M1.
          rewrite !wbytes_inside; rewrite ?length_Z_to_le_bytes; first [reflexivity | tj_zl].
        * rewrite Es, T1. cbn [type_post_s Z.eqb Pos.eqb]. unfold ib_sfields, fixedtables.
          cbn [iset_mode iset_last iset_lencode iset_lenbits iset_distcode iset_distbits is_mode is_last is_wsize
               is_whave is_window is_lencode is_lenbits is_distcode is_distbits ib_codeptr].
          unfold hd4 in DSc, DSW, DWc. unfold M2, infl_fixed_mem, M1.
          split; [cthru|].
          split; [cthru|]. split; [cthru|]. split; [cthru|]. split; [cthru|]. split; [cellsthru|].
          split.
          { intros _. unfold IB_LENFIX, IB_DISTFIX.
            split; [cthru|]. split; [cthru|]. split; [cthru|]. split; [cthru|]. intros o Ho; discriminate Ho. }
          apply (ibarrs_same v (w_s w1)); [reflexivity .. |]. arrs_w Sarrs.
        * exists ma. unfold hd4 in DZS, DZc. unfold M2, infl_fixed_mem, M1. cthru.
        * exact Ep.
        * exact En.
        * exact Ehv.
        * rewrite Ec, T1. reflexivity.
      + unfold hd4 in DS. cthru.
    - (* TABLE *)
      destruct (type_sw_table M R FA S hold bits RNG F9 V25 V21 H28
                  ltac:(lia) ltac:(lia) CS3 Hh ltac:(lia) DS Am_S
                  ltac:(tj_fs) ltac:(tj_fs) Sh12 ltac:(tj_fs) ltac:(tj_fs) Sh8 ltac:(tj_fs) WS Rf Rs Rsh
                  T2)
        as (R' & MS & R25 & R21 & FR).
      apply (POST R' _ MS R25 R21).
      + rewrite FR by reflexivity. exact H17.
      + rewrite FR by reflexivity. exact H28.
      + intros q Hq. apply FR. eapply reg_in_sub; [| exact Hq]. reflexivity.
      + unfold ty_mem. tj_mf.
      + unfold ty_mem.
        apply (ibmem_sstore v (bset_w b w1) w' I0 M _ C HM).
        * intros x Hx; repeat apply wbytes_grows; exact Hx.
        * tj_ho.
        * rewrite Es, T2. cbn [type_post_s Z.eqb Pos.eqb]. unfold ib_sfields.
          cbn [iset_mode iset_last is_mode is_last is_wsize is_whave is_window].
          split; [cthru|].
          split; [cthru|].
          split; [cthru|]. split; [cthru|]. split; [cthru|]. split; [cellsthru|].
          split; [intros Hd; unfold TABLE, LEN in Hd; lia|].
          apply (ibarrs_same v (w_s w1)); [reflexivity .. |]. arrs_w Sarrs.
        * exists ma. cthru.
        * exact Ep.
        * exact En.
        * exact Ehv.
        * rewrite Ec, T2. reflexivity.
      + unfold ty_mem. cthru.
    - (* BAD: invalid block type *)
      destruct (type_sw_bad M R FA S hold bits RNG F9 V25 V21 H28
                  ltac:(lia) ltac:(lia) CS3 Hh ltac:(lia) DS Am_S
                  ltac:(tj_fs) ltac:(tj_fs) Sh12 ltac:(tj_fs) ltac:(tj_fs) Sh8 ltac:(tj_fs) WS Rf Rs Rsh
                  ZP T3 ltac:(lia) CZ3 DZS DZF Am_Z (fp_ZP v RNG FP) (fp_shZP v RNG FP C) ltac:(tj_fs)
                  ltac:(apply (shz0_cell s6a_segs M ZP 112); [lia | lia | lia | exact ZZ | lia])
                  ltac:(tj_fs) ltac:(intros x Hx; apply (bm_map_Z _ _ _ _ HM); lia))
        as (R' & MS & R25 & R21 & FR).
      apply (POST R' _ MS R25 R21).
      + rewrite FR by reflexivity. exact H17.
      + rewrite FR by reflexivity. exact H28.
      + intros q Hq. apply FR. eapply reg_in_sub; [| exact Hq]. reflexivity.
      + tj_mf.
      + apply (ibmem_sstore v (bset_w b w1) w' I0 M _ C HM).
        * intros x Hx; repeat apply wbytes_grows; exact Hx.
        * tj_ho.
        * rewrite Es, T3. cbn [type_post_s Z.eqb Pos.eqb]. unfold ib_sfields.
          cbn [iset_mode iset_last is_mode is_last is_wsize is_whave is_window].
          split; [cthru|].
          split; [cthru|]. split; [cthru|]. split; [cthru|]. split; [cthru|]. split; [cellsthru|].
          split; [intros Hd; unfold BAD, LEN in Hd; lia|].
          apply (ibarrs_same v (w_s w1)); [reflexivity .. |]. arrs_w Sarrs.
        * exists AddrAU.d_infback____str__1. cthru.
        * exact Ep.
        * exact En.
        * exact Ehv.
        * rewrite Ec, T3. reflexivity.
      + cthru.
  Qed.
End Join.
End FXG.
