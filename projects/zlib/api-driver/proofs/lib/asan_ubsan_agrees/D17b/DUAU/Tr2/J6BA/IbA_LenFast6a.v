(*            (shared C5               , rules                ):                                   ,                 11-15 text                                (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* b1 (                ), seat of             ,             the both twin (ASan + UBSan) of                       no
   machine step. What the both image changes (each read on the both listing or on a laid both text):
   - lfw_FA: inflate_fast's frame is 272 bytes (B l.126821 `add sp,sp,-272`), so the zone below the callees' stack
     top is (CSP - 272, 272); left's frame slot is FA + 376 (b3's laid IbA_LenFast3a.lf_post stores it there; b3's
     IbMem6a.ib_rd_f400); and there is ONE ZONE MORE, (FA + 328, 8): the both leg after the call STORES put to its
     frame cell (lf_post, B l.124010 ..; the ASan 1.4 leg keeps put in a2), which IBMEM reads (IbCtx6a's bm_put);
   - ibmem_lenfastA is RE-STATED in one premise: `cell M' (FA + 328) 8 (W + ir_put (w_r w'))` where the template has
     `exists p0, cell M' (FA + 296) 8 p0` (b3's both IbMem6a.ibmem_gen4 asks the cell with its value);
   - the frame below the saves is 504 bytes (b3's kit), where the template says 472.
   disj_sub, disj_consA, ib_rd_swo_sw and ib_rd_swo_Z56 keep the template's words. *)
(* ZIB_A, LEN's fast path (g-residue,           ): the memory after it on the dsl ASan image (the twin of
   J6BP/IbA_LenFast4p): IBMEM for the state the fast path leaves, from IBMEM before it, the zones the fast path writes
   (inflate_fast's frame below the callees' stack top, strm's cursors and msg, the state's mode / whave / hold / bits,
   the window, then put in frame 288 and next at NF + 32) and the cells it leaves there, through IbMem6a.ibmem_gen4.
   The unread input only shrinks from its front. zlib 1.4 (unit-d           ): the frame store is left's slot
   FA + 392, not put's (put stays in a2). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState InflateArms InfBack.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require StackA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowE1.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require ZArmsGen.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbLib6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbMem6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbRt6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbIn6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbOut6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbWin6a.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

Lemma disj_sub : forall a1 n1 a2 n2 a n, a1 <= a2 -> a2 + n2 <= a1 + n1 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.disj_franges [(a1, n1)] a n -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.disj_franges [(a2, n2)] a n.
Proof. intros a1 n1 a2 n2 a n H1 H2 D x Hx [Hin|[]]. apply (D x Hx). left. lia. Qed.

Lemma disj_consA : forall a1 n1 F a n, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.disj_franges [(a1, n1)] a n -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.disj_franges F a n ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.disj_franges ((a1, n1) :: F) a n.
Proof. intros a1 n1 F a n H1 H2 x Hx [H|H]; [exact (H1 x Hx (or_introl H)) | exact (H2 x Hx H)]. Qed.

(** the zones LEN's fast path writes *)
Definition lfw_FA (v : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.ibcv) : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.franges :=
  [(OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.bc_CSP v - 272, 272); (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.bc_ZP v, 56); (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.bc_S v + 8, 4); (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.bc_S v + 76, 4); (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.bc_S v + 96, 12); (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.bc_W v, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.bc_WN v);
   (* both: the leg after the call stores put to its frame cell FA + 328 and left to its frame cell FA + 376
      (b3's laid IbA_LenFast3a.lf_post) *)
   (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.fa_of (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.bc_sp v) + 328, 8); (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.fa_of (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.bc_sp v) + 376, 8); (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.bc_NF v + 32, 8)].

Section Post.
  Variable v : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.ibcv.
  Hypothesis C : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.ibctx v.
  Local Abbreviation S := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.bc_S v). Local Abbreviation FA := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.fa_of (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.bc_sp v)). Local Abbreviation ZP := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.bc_ZP v).
  Local Abbreviation W := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.bc_W v). Local Abbreviation WN := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.bc_WN v). Local Abbreviation NF := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.bc_NF v).
  Local Abbreviation CSP := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.bc_CSP v). Local Abbreviation CP := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.bc_CP v).

  Lemma ib_rd_swo_sw : forall a n, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbMem6a.ib_rd_swo v a n -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbMem6a.ib_rd_sw v a n.
  Proof.
    intros a n H. destruct H as [H|[[]|[H|[[]|[[H|[]]|[[]|H]]]]]].
    - left. exact H.
    - right; right; left. exact H.
    - right; right; right; right; left. left. exact H.
    - right; right; right; right; right; right. exact H.
  Qed.

  (* strm's first 56 bytes, apart from what IBMEM reads but strm->state (ib_rd_sw_Z48's proof, widened) *)
  Lemma ib_rd_swo_Z56 : forall a n, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbMem6a.ib_rd_swo v a n -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.disj_franges [(ZP, 56)] a n.
  Proof using C.
    intros a n Hrd. pose proof (fa_of_bounds (bc_sp v)) as (Fa1 & Fa2). unfold IB_SAVE in Fa1, Fa2.
    pose proof (bx_ZP v C) as (CZ1 & CZ2 & CZ3). pose proof (bx_NF v C) as (CNF1 & CNF2 & CNF3).
    pose proof (bx_am v C) as (Am_C & Am_F & Am_N & Am_Z & Am_S & Am_P & Am_W & Am_I & Am_n & Am_lf & Am_df & Am_or
                               & Am_g & Am_v).
    pose proof (bx_o_Z v C) as OZ.
    intros x Hx Hin. cbn [in_franges] in Hin. destruct Hin as [Hin|[]].
    destruct Hrd as [H|[[]|[H|[[]|[H|[[]|[H|[H|[H|[H|[H|[H|H]]]]]]]]]]]].
    + exact (proj1 (proj2 (bx_d_sZ v C x ltac:(lia))) ltac:(lia)).
    + lia.
    + pose proof (bx_d_ZC v C). lia.
    + pose proof (bx_d_IZ v C). lia.
    + pose proof (bx_d_NZ v C). lia.
    + unfold RODA_LO, RODA_HI in *. lia.
    + destruct H as [-> ->]. unfold A_SHGOT in *. lia.
    + destruct H as [-> ->]. unfold A_SHVAR in *. lia.
    + destruct H as (P & len' & HinP & HL & -> & ->).
      assert (AmP : amem_rng P len').
      { unfold ib_shz_rngs in HinP. cbn in HinP.
        repeat (destruct HinP as [HinP|HinP]; [injection HinP as <- <-; assumption|]). contradiction. }
      exact (no_shadow_in ZP 112 P len' x Am_Z AmP HL ltac:(lia) Hx).
    + destruct H as [-> ->].
      apply (shadow_apart (bc_NF v) IB_NFR ZP 112 (bc_NF v + 32) Am_N Am_Z ltac:(unfold IB_NFR; lia)). lia.
  Qed.

  Lemma ib_rd_swo_lfw : forall a n, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbMem6a.ib_rd_swo v a n -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.disj_franges (lfw_FA v) a n.
  Proof using C.
    intros a n H. pose proof (ib_rd_swo_sw a n H) as Hsw. pose proof (ib_rd_swo_rd v a n H) as Hrd.
    pose proof (ib_rd_cstk v C a n Hrd) as Hst. unfold StackA.stk_out in Hst.
    pose proof (bx_W v C) as (CW1 & CW2 & CW3).
    unfold lfw_FA.
    apply disj_consA; [apply (disj_sub (CSP - IB_CSTK) IB_CSTK); [unfold IB_CSTK; lia | unfold IB_CSTK; lia|];
                       intros x Hx Hin; apply (Hst x Hx); cbn [in_franges] in Hin |- *; tauto|].
    apply disj_consA; [exact (ib_rd_swo_Z56 a n H)|].
    apply disj_consA; [exact (ib_rd_sw_S v C 8 4 a n ltac:(lia) ltac:(lia) Hsw)|].
    apply disj_consA; [exact (ib_rd_sw_S v C 76 4 a n ltac:(lia) ltac:(lia) Hsw)|].
    apply disj_consA; [exact (ib_rd_sw_S v C 96 12 a n ltac:(lia) ltac:(lia) Hsw)|].
    apply disj_consA; [replace W with (W + 0) at 1 by lia; exact (ib_rd_sw_W v C 0 WN a n ltac:(lia) ltac:(lia) Hsw)|].
    apply disj_consA; [exact (ib_rd_sw_f288 v C a n Hsw)|].
    apply disj_consA; [exact (ib_rd_f400 v C a n Hrd)|].
    intros x Hx Hin. cbn [in_franges] in Hin. destruct Hin as [Hin|[]].
    refine (ib_rd_next v C a n _ x Hx (or_introl Hin)).
    unfold ib_rd_nx.
    destruct Hsw as [[[Hs|Hs]|Hs]|[[]|[Hs|[[]|[[Hs|Hs]|[[]|Hs]]]]]].
    - left. left. lia.
    - left. left. lia.
    - left. right. exact Hs.
    - right. right. left. lia.
    - right. right. right. right. left. lia.
    - right. right. right. right. left. lia.
    - right. right. right. right. right. right. exact Hs.
  Qed.

  Lemma ibmem_lenfastA : forall (b : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.ibst) (I0 : Z) (M M' : word -> option byte) (w' : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iw),
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.IBMEM v b I0 M ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.agree_out (lfw_FA v) M M' -> (forall x : word, M x <> None -> M' x <> None) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbMem6a.ib_sfields v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_s w') M' ->
    (* both: put's frame cell holds the new put (the leg after the call stores it) *)
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M' (FA + 328) 8 (W + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_put (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r w')) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M' (NF + 32) 8 (I0 + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_next (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r w')) ->
    (exists ma, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M' (ZP + 48) 8 ma) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ic_input (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_c w') = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ic_input (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_c (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b)) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_next (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b)) <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_next (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r w') -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_have (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r w') ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_next (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r w') + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_have (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r w') = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_next (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b)) + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_have (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b)) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.IBMEM v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.bset_w b w') I0 M'.
  Proof using C.
    intros b I0 M M' w' HM HA HG SF Cput Cnx Cmsg Ein Enx Ehv Esum.
    pose proof (bx_sp v C) as (Csp1 & Csp2 & Csp3 & Csp4). pose proof (bx_ZP v C) as (CZ1 & CZ2 & CZ3).
    pose proof (bx_S v C) as (CS1 & CS2 & CS3). pose proof (bx_W v C) as (CW1 & CW2 & CW3).
    pose proof (bx_CP v C) as (CC1 & CC2 & CC3). pose proof (bx_NF v C) as (CNF1 & CNF2 & CNF3).
    pose proof (bx_INP v C) as (CI1 & CI2 & CI3). pose proof (bx_NIN v C) as (NI1 & NI2 & NI3 & NI4).
    pose proof (bx_CSP v C) as (CC'1 & CC'2 & CC'3).
    pose proof (bx_am v C) as (Am_C & Am_F & Am_N & Am_Z & Am_S & Am_P & Am_W & Am_I & Am_n & _).
    pose proof (fa_of_bounds (bc_sp v)) as (Fa1 & Fa2). unfold IB_SAVE, IB_NFR, IB_CSTK in *.
    (* every written zone was mapped *)
    assert (MapF : forall x : word, in_franges (lfw_FA v) (bv_unsigned x) -> M x <> None).
    { intros x Hx. unfold lfw_FA in Hx. cbn [in_franges] in Hx.
      destruct Hx as [Hx|[Hx|[Hx|[Hx|[Hx|[Hx|[Hx|[Hx|[Hx|[]]]]]]]]]].
      - apply (bm_map_cs _ _ _ _ HM). unfold IB_CSTK. lia.
      - apply (bm_map_Z _ _ _ _ HM). lia.
      - apply (bm_map_S _ _ _ _ HM). lia.
      - apply (bm_map_S _ _ _ _ HM). lia.
      - apply (bm_map_S _ _ _ _ HM). lia.
      - apply (bm_map_W _ _ _ _ HM). lia.
      - apply (bm_map_f _ _ _ _ HM). lia.
      - apply (bm_map_f _ _ _ _ HM). lia.
      - apply (bm_map_N _ _ _ _ HM). unfold IB_NFR. lia. }
    pose proof (bm_sh _ _ _ _ HM) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Stk).
    pose proof (bm_inrng _ _ _ _ HM) as (Mrng0 & Mrng1).
    assert (DjI : forall a' n', (bc_NIN v <= a' /\ a' + n' <= bc_NIN v + bc_NN v)
                                \/ (bc_INP v <= a' /\ a' + n' <= bc_INP v + bc_INN v) -> disj_franges (lfw_FA v) a' n').
    { intros a' n' Ha. apply ib_rd_swo_lfw. unfold ib_rd_swo. right; right; right; right; right; right.
      destruct Ha as [Ha|Ha]; [right; left | left]; lia. }
    assert (DjC : forall a' n', CP <= a' -> a' + n' <= CP + 48 -> disj_franges (lfw_FA v) a' n').
    { intros a' n' H1 H2 x Hx Hin. unfold lfw_FA in Hin. cbn [in_franges] in Hin.
      pose proof (bx_d_sC v C x ltac:(lia)) as (N1 & N2 & N3). pose proof (bx_d_ZC v C) as D1.
      pose proof (bx_d_SC v C) as D2. pose proof (bx_d_CW v C) as D3. unfold IB_CSTK, IB_NFR in *. lia. }
    destruct (bm_ctx _ _ _ _ HM) as (Cinp & Cinn & Csrv & Ctot & Ccal & Cstp & Chh).
    apply (ibmem_gen4 v b w' (b_i b) (b_o b) I0 I0 M M' (lfw_FA v) C HM HA HG).
    - exact (mem_inv_agree (lfw_FA v) M M' HA MapF (bm_inv _ _ _ _ HM)).
    - exact ib_rd_swo_lfw.
    - unfold StackA.stk_shz0 in *. eapply shz0_agree; [exact HA | | exact Stk].
      intros y Hy Hin. unfold lfw_FA in Hin. cbn [in_franges] in Hin.
      assert (AmC : amem_rng (CSP - 16384) 16384) by exact Am_C.
      assert (AmF : amem_rng FA 504) by (clear - Am_F Fa1 Fa2; unfold amem_rng in *; lia).
      destruct Hin as [Hin|[Hin|[Hin|[Hin|[Hin|[Hin|[Hin|[Hin|[Hin|[]]]]]]]]]].
      + apply (no_shadow_in (CSP - 16384) 16384 (CSP - 16384) 16384 y AmC AmC ltac:(lia) ltac:(lia) Hy).
      + apply (no_shadow_in ZP 112 (CSP - 16384) 16384 y Am_Z AmC ltac:(lia) ltac:(lia) Hy).
      + apply (no_shadow_in S 7176 (CSP - 16384) 16384 y Am_S AmC ltac:(lia) ltac:(lia) Hy).
      + apply (no_shadow_in S 7176 (CSP - 16384) 16384 y Am_S AmC ltac:(lia) ltac:(lia) Hy).
      + apply (no_shadow_in S 7176 (CSP - 16384) 16384 y Am_S AmC ltac:(lia) ltac:(lia) Hy).
      + apply (no_shadow_in W WN (CSP - 16384) 16384 y Am_W AmC ltac:(lia) ltac:(lia) Hy).
      + apply (no_shadow_in FA 504 (CSP - 16384) 16384 y AmF AmC ltac:(lia) ltac:(lia) Hy).
      + apply (no_shadow_in FA 504 (CSP - 16384) 16384 y AmF AmC ltac:(lia) ltac:(lia) Hy).
      + apply (no_shadow_in NF 64 (CSP - 16384) 16384 y Am_N AmC ltac:(lia) ltac:(lia) Hy).
    - exact SF.
    - exact Cput.
    - exact Cnx.
    - (* the unread input: a suffix of what was unread *)
      rewrite Ein. intros j Hj.
      assert (Hj' : 0 <= ir_next (w_r w') - ir_next (w_r (b_w b)) + j < ir_have (w_r (b_w b))) by lia.
      pose proof (bm_in _ _ _ _ HM _ Hj') as Cj. cbv beta in Cj |- *.
      replace (ir_next (w_r (b_w b)) + (ir_next (w_r w') - ir_next (w_r (b_w b)) + j)) with (ir_next (w_r w') + j)
        in Cj by lia.
      replace (I0 + ir_next (w_r (b_w b)) + 1 * (ir_next (w_r w') - ir_next (w_r (b_w b)) + j))
        with (I0 + ir_next (w_r w') + 1 * j) in Cj by lia.
      destruct Mrng1 as [H0|Hr]; [lia|].
      eapply cell_agree_out; [exact HA | apply DjI | lia | lia | exact Cj].
      cbn [Z.of_nat Pos.of_succ_nat]. destruct Hr as [Hr|Hr]; [left | right]; lia.
    - split; [exact Ehv|].
      destruct (Z.eq_dec (ir_have (w_r w')) 0) as [H0|H1]; [left; exact H0|right].
      destruct Mrng1 as [H0|[Hr|Hr]]; [lia | left | right]; lia.
    - eapply cell_agree_out; [exact HA | apply DjC; lia | lia | lia | exact Cinn].
    - eapply cell_agree_out; [exact HA | apply DjC; lia | lia | lia | exact Csrv].
    - intros H. destruct (bm_inp _ _ _ _ HM H) as [Hl Hc]. split; [exact Hl|].
      eapply cells_agree_out; [exact HA | apply DjI; right; lia | lia | lia | lia | exact Hc].
    - exact Cmsg.
    - eapply cell_agree_out; [exact HA | apply DjC; lia | lia | lia | exact Ctot].
    - eapply cell_agree_out; [exact HA | apply DjC; lia | lia | lia | exact Ccal].
    - eapply cell_agree_out; [exact HA | apply DjC; lia | lia | lia | exact Cstp].
    - eapply cell_agree_out; [exact HA | apply DjC; lia | lia | lia | exact Chh].
  Qed.
End Post.
End FXG.
