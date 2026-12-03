(*                      (                                   ;                    / route          ): the AU edition of
   the 11-15 Both D17b/Both/DUA/Sp/A_stgSA.v (      unreplayed copy, 0 replay lines), names kept (   ), by the Both route:
   port_r4 +            , retarget_r5 +             (                         ). The route holds because the AU r2
   stage_bytes is EQUAL up to addresses to the 11-15 Both asan-ubsan build's (288 bytes, 72 instructions; its walked callees
   dsl_u8 / dsl_hget / dsl_fill / dsl_take differ only in auipc low halves that resolve to the same symbol + offset;
   __asan_memcpy is the runtime contract asan_memcpy_run6aF). The stale absolute addresses the 11-15 comments kept (an
   older listing) are written as symbol + offset (comments only).
   CHANGE (way (B)): A_tr_IA.i1_vA -> A_stgHA.i1_vA (the same definition, verbatim there). *)
(*            (shared C5               , rules                ):                           ,                 11-15 text                            (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*                             (      ): over                                                              5 border Require(s) re-pointed at the twin's D17b/ texts, 9 line(s) changed; nothing else differs *)
(* g-residue (               ),           ;                        (a copy of       's s3g_twin         , with Require join / split and the body's whole paths): the both twin of                  (md5         ): rule 2; no other change. *)
(*         (ASan stage site,           ): stage_bytes(V, D, cap, kind) on the dsl ASan image from its entry to its
   return, the twin of                               the head (A_stgHA.stg_headA, the choice byte) and the three paths
   (A_stgTA.stg_takeA, A_stgF2A.stg_fillA, A_stgGA.stg_hgetA) over one continuation (A_stgCA.stgK) for H_stage's
   stage_res. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState.
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowWrA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import VmCells.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require RtCellsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Callee6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require CalleeF6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require Import USpTac. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp Require Import U_u8. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp Require Import U_u32. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp Require Import H_u16. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp Require Import H_hget.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp Require H_stage.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import ShadowKitA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_u32. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_hclearA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_stgHA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_stgTA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_stgF2A. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_stgGA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import A_stgCA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp Require Import FpKitA.   (* LAST: the footprint kit *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation mem := (word -> option byte).
Local Notation wz z := (Z_to_bv 64 z).

Section StgSA.
  Context {rc : runConstT}.

  (* a premise of a path lemma: a hypothesis, an arithmetic fact, or one of them with STG_STACK / VSIZE unfolded *)
  Local Ltac stg_close :=
    first [ eassumption | lia | (unfold STG_STACK; eassumption) | (unfold STG_STACK, VSIZE in *; lia) ].

  Lemma dsl_stage_specA : forall (Q : machine_state -> Prop) (RNG : footprint) (sp lo vA D cap kind : Z) (v : vmc)
      (P : list byte) (m : mem) (F : bvmap 5 word) (fc : bv 32) (hsrc junkc : list byte)
      (x1 x3 x4 x5 x6 x7 x8 x9 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    CalleeF6a.asan_memcpy_run6aF ->
    stgK Q RNG sp lo vA D cap v P m F fc x1 x3 x4 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27
         (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp.H_stage.stage_res v P cap kind hsrc) ->
    VAT psegs m vA v -> u8ro psegs m (mv_prog v) P -> mem_inv psegs m -> u8_pre vA v P ->
    stk psegs m lo sp -> rw_cells psegs m D [CB (Z.to_nat cap) junkc] ->
    shbase_ok psegs m -> shz0 psegs m vA VSIZE -> shz psegs m (mv_prog v) (mv_prog_len v) ->
    stk_shz0 psegs m sp STG_STACK -> RtCellsA.rt_cellsA m ->
    0 <= kind < 2^31 ->
    (* the handle the hget path's scan hits *)
    (forall k p n, hget_res (A_stgHA.i1_vA v) P kind = Some (k, p, n) -> p <> 0 ->
       bytes_at psegs m p hsrc /\ Z.of_nat (length hsrc) = n /\ 0 <= p /\ p + n <= lo
       /\ (D + cap <= p \/ p + n <= D) /\ (p + n <= vA \/ vA + VSIZE <= p) /\ A_stgTA.sliceS RNG m p n) ->
    (* placement *)
    0 < cap <= 65535 -> sp mod 16 = 0 -> lo + STG_STACK <= sp -> ATOP <= lo -> HIGHMEM_LO + STG_STACK <= sp ->
    sp <= 2 ^ 47 -> (sp <= vA \/ vA + VSIZE <= lo) -> amem_rng vA VSIZE -> AddrAU.img_hi <= vA ->
    mv_prog v + mv_prog_len v <= lo -> amem_rng (mv_prog v) (mv_prog_len v) -> 0 < mv_prog_len v ->
    0 < D -> AddrAU.img_hi <= D -> amem_rng D cap -> D + cap <= lo ->
    (vA + VSIZE <= D \/ D + cap <= vA) -> (mv_prog v + mv_prog_len v <= D \/ D + cap <= mv_prog v) ->
    (* the slices: the program and the buffer *)
    A_stgTA.sliceS RNG m (mv_prog v) (mv_prog_len v) -> A_stgTA.sliceS RNG m D cap ->
    rng RNG (shadow_of D) (Z.of_nat (nshz D cap)) ->
    (* the footprint *)
    rng RNG AddrAU.img_lo (AddrAU.img_hi - AddrAU.img_lo) -> rng RNG lo (sp - lo) ->
    rng RNG (shadow_of lo) (shadow_of sp - shadow_of lo) ->
    rng RNG vA VSIZE -> rng RNG (shadow_of vA) (Z.of_nat (nshz vA VSIZE)) ->
    rng RNG (mv_prog v) (mv_prog_len v) ->
    rng RNG (shadow_of (mv_prog v)) (Z.of_nat (nshz (mv_prog v) (mv_prog_len v))) ->
    evtF psegs RNG Q (MS (mkR x1 (wz sp) x3 x4 x5 x6 x7 x8 x9 (wz vA) (wz D) (wz cap) (wz kind) x14 x15 x16 x17 x18 x19
                              x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         F (wz A_stgHA.A_STG) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros AMC K V PB MI PRE ST DC SHB0 SZV SZP SZS RTC KR HS CAP SP16 LOs LOA HM SP47 SEPV RV VIM
      SEPP RPg PLP D0 DIM DAM DLO SEPVD SEPPD SLP SLD FDS FIMG FST FSTS FV FVS FP FPS.
    pose proof PRE as (WF & AL & VP & VB & PL & PCFE & FEPL & PP & SEP).
    unfold STG_STACK in *.
    assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
    eapply A_stgHA.stg_headA; try stg_close.
    (* THE BOTH TWIN (g-residue           ): the laid both head (A_stgHA.stg_headA) frees a3 too (y13) and writes a
       64-byte frame (sp - 64 .. sp; ASan 48) *)
    intros pick pc' m' junk y1 y10 y11 y12 y13 y14 y15 Epk Epc V1 PB1 MI1 ST1 FR1 SHB1 SZV1 SZP1 MU1 WM1.
    (* the entry's facts at m': the head wrote V's cursor and its own 48 bytes *)
    assert (BAND1 : forall x, SHB <= x < HIGHMEM_LO -> outside [(vA + 16, vA + 24); (sp - 64, sp)] x).
    { intros x Hx. cbn [outside]. unfold amem_rng, SHB, HIGHMEM_LO, VSIZE in *. repeat split; try exact I; lia. }
    assert (MUW : munch (stgW sp vA D cap) m m').
    { eapply munch_weaken; [| exact MU1]. intros x Hx. unfold stgW, STG_STACK in Hx. cbn [outside] in Hx |- *.
      destruct Hx as (H1 & H2 & H3 & H4 & _). repeat split; try exact I; lia. }
    assert (DC1 : rw_cells psegs m' D [CB (Z.to_nat cap) junkc]).
    { eapply rw_cells_transport; [exact DC| exact MU1| exact WM1|]. cbn [disjoint_from cells_size csize].
      rewrite Nat.add_0_r, Z2Nat.id by lia. unfold VSIZE in *. repeat split; lia. }
    assert (SZS1 : stk_shz0 psegs m' sp (48 + 4096)).
    { unfold stk_shz0 in *. eapply A_u32.shz0_munch; [| | | exact BAND1| exact SZS| exact MU1]; lia. }
    assert (RTC1 : RtCellsA.rt_cellsA m').
    { eapply A_hclearA.rt_cellsA_munch; [exact RTC| exact MU1| exact WM1|]; intros x Hx; cbn [outside];
        unfold amem_rng, SHB, HIGHMEM_LO, VSIZE in *; repeat split; try exact I; lia. }
    assert (SLP1 : A_stgTA.sliceS RNG m' (mv_prog v) (mv_prog_len v)).
    { eapply A_stgTA.sliceS_munch; [exact SLP| exact MU1| exact WM1| lia| unfold amem_rng, SHB in RPg; lia| exact BAND1]. }
    assert (SLD1 : A_stgTA.sliceS RNG m' D cap).
    { eapply A_stgTA.sliceS_munch; [exact SLD| exact MU1| exact WM1| lia| unfold amem_rng, SHB in DAM; lia| exact BAND1]. }
    assert (HS1 : forall k p n, hget_res (A_stgHA.i1_vA v) P kind = Some (k, p, n) -> p <> 0 ->
       bytes_at psegs m' p hsrc /\ Z.of_nat (length hsrc) = n /\ 0 <= p /\ p + n <= lo
       /\ (D + cap <= p \/ p + n <= D) /\ (p + n <= vA \/ vA + VSIZE <= p) /\ A_stgTA.sliceS RNG m' p n).
    { intros k p n HR PN. destruct (HS k p n HR PN) as (HB & HL & HP0 & HPL & HSD & HSV & HSL).
      split; [eapply bytes_at_transport; [exact HB| exact MU1|]; cbn [disjoint_from]; unfold VSIZE in *; repeat split; lia|].
      split; [exact HL|]. split; [exact HP0|]. split; [exact HPL|]. split; [exact HSD|]. split; [exact HSV|].
      eapply A_stgTA.sliceS_munch; [exact HSL| exact MU1| exact WM1| lia| lia| exact BAND1]. }
    pose proof (u8_pre_next vA v P PRE) as PRE1. fold (A_stgHA.i1_vA v) in PRE1.
    assert (EPG : mv_prog (A_stgHA.i1_vA v) = mv_prog v) by reflexivity.
    assert (EPL : mv_prog_len (A_stgHA.i1_vA v) = mv_prog_len v) by reflexivity.
    pose proof (Z.mod_pos_bound (u8_val v P) 3 ltac:(lia)) as M3.
    destruct (SLD1 D cap ltac:(lia) ltac:(lia) ltac:(lia)) as (SHD1 & _ & RDD1 & _).
    destruct (Z.eq_dec pick 1) as [P1|N1]; [| destruct (Z.eq_dec pick 2) as [P2|N2]].
    - (* the literal path *)
      assert (ER : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp.H_stage.stage_res v P cap kind hsrc = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp.H_stage.take_src (A_stgHA.i1_vA v) P cap).
      { unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp.H_stage.stage_res. cbv zeta. rewrite <- Epk, P1. reflexivity. }
      rewrite ER in K. rewrite Epc, P1. cbv beta iota zeta. change (1 =? 1) with true. cbv iota.
      eapply A_stgTA.stg_takeA; stg_close.
    - (* the filler path *)
      assert (ER : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp.H_stage.stage_res v P cap kind hsrc = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp.H_stage.fill_src (A_stgHA.i1_vA v) P cap).
      { unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp.H_stage.stage_res. cbv zeta. rewrite <- Epk, P2. reflexivity. }
      rewrite ER in K. rewrite Epc, P2. change (2 =? 1) with false. change (2 =? 2) with true. cbv iota.
      eapply A_stgF2A.stg_fillA; stg_close.
    - (* the handle path *)
      assert (P0 : pick = 0) by lia.
      assert (ER : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp.H_stage.stage_res v P cap kind hsrc = A_stgGA.hget_resS (A_stgHA.i1_vA v) P cap kind hsrc).
      { unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp.H_stage.stage_res. cbv zeta. rewrite <- Epk, P0. reflexivity. }
      rewrite ER in K. rewrite Epc, P0. change (0 =? 1) with false. change (0 =? 2) with false. cbv iota.
      eapply A_stgGA.stg_hgetA; stg_close.
  Qed.
End StgSA.
