(*                      (claim            ,                C2): r2 port of         D17b/DUA/Sp/A_stgGA.v (replay 0), names kept;
   relabel_a1 +                      (RSEG page bound seg1_lo + 0x1000; r2 twins of A_u16 / H_hput) + repath_a1;      proof-only lia context cuts (                         ). *)
(* reloc14 12b181a88c622f3cf8fb53a211f5dafc *)
(*         (ASan stage site,           ): stage_bytes' handle path on the dsl ASan image (P_stage's stageP_hget_path):
   at [a1115] (pick 0) n := 0 in the frame's word at sp - 48, p = dsl_hget(V, kind, &n) (A_hgetA.dsl_hget_specA);
   p = 0 -> the filler (A_stgF2A.stg_fillA); else n' = min(n, cap): n' <> 0 -> the copy tail (A_stgCA.stg_copy2A) of
   the handle's first n' bytes [hsrc], n' = 0 -> the epilogue (A_stgCA.stg_epi2A). The result is H_stage.stage_res's
   pick-0 branch. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Dsl Require DslBytes DslState.
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA StackA ShadowWrA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import VmCells.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Segs6a RtCellsA Callee6a CalleeF6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common Require Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Sp Require Import USpTac. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Sp Require Import U_u8. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Sp Require Import U_u32. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Sp Require Import H_u16. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Sp Require Import H_hget.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Sp Require H_stage.   (* fill_src: image-free, already in the cone (ArmKitM1A) *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import ShadowKitA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_u32 A_hgetA A_cstrWA A_hclearA A_stgHA A_stgPA A_stgTA A_stgF2A.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import A_stgCA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA.Sp Require Import FpKitA.   (* LAST: the footprint kit *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation mem := (word -> option byte).
Local Notation wz z := (Z_to_bv 64 z).

(** stage_res's pick-0 result from the handle path's record [vc] *)
Definition hget_resS (vc : vmc) (P : list byte) (cap kind : Z) (hsrc : list byte) : list byte * vmc :=
  let v2 := set_pc vc (u8_pc vc) in
  match hget_res vc P kind with
  | Some (_, p, n) => if p =? 0 then H_stage.fill_src v2 P cap else (firstn (Z.to_nat (Z.min n cap)) hsrc, v2)
  | None => H_stage.fill_src v2 P cap
  end.

Section StgGA.
  Context {rc : runConstT}.
  Variables (Q : machine_state -> Prop) (RNG : footprint) (sp lo vA D cap : Z) (v0 : vmc) (P : list byte) (m0 : mem)
            (F : bvmap 5 word) (fc : bv 32) (x1 x3 x4 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word).
  Local Notation KS res := (stgK Q RNG sp lo vA D cap v0 P m0 F fc x1 x3 x4 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 res).
  Local Notation WS := (stgW sp vA D cap).

  (* the closers of stg_hgetA's exits: every premise is a hypothesis of the proof, an arithmetic fact, or one of them
     with STG_STACK / VSIZE unfolded *)
  Local Ltac stg_close :=
    first [ eassumption | lia | (unfold STG_STACK; eassumption) | (unfold STG_STACK, VSIZE in *; lia) ].
  Local Ltac stg_fill_exit :=
    replace (sp + -48) with (sp - 48) by lia; eapply A_stgF2A.stg_fillA; stg_close.

  Lemma stg_hgetA : forall (vc : vmc) (m : mem) (c0 junkc hsrc : list byte) (kind : Z)
      (y1 y5 y6 y7 y10 y11 y12 y14 y15 x16 x17 y28 y29 y30 y31 : word),
    CalleeF6a.asan_memcpy_run6aF -> KS (hget_resS vc P cap kind hsrc) ->
    u8_pre vA vc P -> mv_prog vc = mv_prog v0 -> mv_prog_len vc = mv_prog_len v0 ->
    VAT psegs m vA vc -> u8ro psegs m (mv_prog v0) P -> mem_inv psegs m ->
    stk psegs m lo (sp - 48) -> rw_cells psegs m (sp - 48) [CB 8 c0; C8 x19; C8 x18; C8 x9; C8 x8; C8 x1] ->
    rw_cells psegs m D [CB (Z.to_nat cap) junkc] ->
    munch WS m0 m -> wmono psegs m0 m ->
    shbase_ok psegs m -> shz0 psegs m vA VSIZE -> shz psegs m (mv_prog v0) (mv_prog_len v0) ->
    stk_shz0 psegs m sp STG_STACK -> RtCellsA.rt_cellsA m ->
    0 <= kind < 2^31 ->
    (* the handle the scan hits: its bytes, below the stack, apart from D, with its slice facts *)
    (forall k p n, hget_res vc P kind = Some (k, p, n) -> p <> 0 ->
       bytes_at psegs m p hsrc /\ Z.of_nat (length hsrc) = n /\ 0 <= p /\ p + n <= lo
       /\ (D + cap <= p \/ p + n <= D) /\ (p + n <= vA \/ vA + VSIZE <= p) /\ A_stgTA.sliceS RNG m p n) ->
    (* placement *)
    0 < cap <= 65535 -> sp mod 16 = 0 -> lo + STG_STACK <= sp -> ATOP <= lo -> HIGHMEM_LO + STG_STACK <= sp ->
    sp <= 2 ^ 47 -> (sp <= vA \/ vA + VSIZE <= lo) -> amem_rng vA VSIZE -> AddrA.img_hi <= vA ->
    mv_prog v0 + mv_prog_len v0 <= lo -> amem_rng (mv_prog v0) (mv_prog_len v0) -> 0 < mv_prog_len v0 ->
    0 < D -> AddrA.img_hi <= D -> amem_rng D cap -> D + cap <= lo ->
    (vA + VSIZE <= D \/ D + cap <= vA) -> (mv_prog v0 + mv_prog_len v0 <= D \/ D + cap <= mv_prog v0) ->
    (* the buffer: its slice facts and its shadow's footprint *)
    A_stgTA.sliceS RNG m D cap -> rng RNG (shadow_of D) (Z.of_nat (nshz D cap)) ->
    (* the footprint *)
    rng RNG AddrA.img_lo (AddrA.img_hi - AddrA.img_lo) -> rng RNG lo (sp - lo) ->
    rng RNG (shadow_of lo) (shadow_of sp - shadow_of lo) ->
    rng RNG vA VSIZE -> rng RNG (shadow_of vA) (Z.of_nat (nshz vA VSIZE)) ->
    rng RNG (mv_prog v0) (mv_prog_len v0) ->
    rng RNG (shadow_of (mv_prog v0)) (Z.of_nat (nshz (mv_prog v0) (mv_prog_len v0))) ->
    evtF psegs RNG Q (MS (mkR y1 (wz (sp - 48)) x3 x4 y5 y6 y7 (wz cap) (wz D) y10 y11 y12 (wz kind) y14 y15 x16 x17
                              (wz vA) (wz SHB) x20 x21 x22 x23 x24 x25 x26 x27 y28 y29 y30 y31)
                         F (wz A_stgHA.A_STG_HGET) fc None m (seg_rom psegs)).
  Proof.
    intros until y31. intros AMC K PRE EPG EPL V PB MI ST FR DC MU0 WM0 SHB0 SZV SZP SZS RTC KR HS CAP SP16 LOs LOA HM
      SP47 SEPV RV VIM SEPP RPg PLP D0 DIM DAM DLO SEPVD SEPPD SLD FDS FIMG FST FSTS FV FVS FP FPS.
    pose proof PRE as (WF & AL & VP & VB & PL & PCFE & FEPL & PP & SEP).
    rewrite EPL in PL, FEPL. rewrite EPG in PP. rewrite EPG, EPL in SEP.
    unfold STG_STACK in *. unfold A_stgHA.A_STG_HGET.
    assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
    (* the frame: the out slot (sp - 48) as one word, and the saved registers *)
    apply (proj1 (Startup_kit.rw_cells_app psegs m (sp - 48) [CB 8 c0] _)) in FR. destruct FR as [FA FS].
    cbn [cells_size csize] in FS. replace (sp - 48 + Z.of_nat 8) with (sp + -40) in FS by lia.
    pose proof (A_cstrWA.rw_cells_CB8_C8A m (sp - 48) c0 FA) as OC. clear FA.
    assert (SZO : shz0 psegs m (sp - 48) 8).
    { unfold stk_shz0 in SZS. apply (ShadowKitA.shz0_sub psegs m (sp - (48 + 4096)) (48 + 4096)); [lia| lia| lia| lia| lia| exact SZS]. }
    replace (sp - 48) with (sp + -48) in * by lia.
    unfold stgW, STG_STACK in MU0.   (* the kit checks every store against each munch fact's list *)
    pose proof (munch_refl [(sp + -48, sp + -40)] m) as MUs. pose proof (wmono_refl psegs m) as WMs.
    assert (BANDs : forall x, SHB <= x < HIGHMEM_LO -> outside [(sp + -48, sp + -40)] x).
    { intros x Hx. cbn [outside]. unfold SHB, HIGHMEM_LO in *. repeat split; try exact I; lia. }
    (* the facts the kit does not carry across a store: hidden, carried by MUs *)
    assert (Vh : id (VAT psegs m vA vc)) by exact V. clear V.
    assert (Hh : id (shbase_ok psegs m /\ shz0 psegs m vA VSIZE /\ shz psegs m (mv_prog v0) (mv_prog_len v0)
                     /\ stk_shz0 psegs m sp (48 + 4096) /\ RtCellsA.rt_cellsA m /\ stk psegs m lo (sp + -48)
                     /\ A_stgTA.sliceS RNG m D cap)) by (exact (conj SHB0 (conj SZV (conj SZP (conj SZS (conj RTC (conj ST SLD))))))).
    clear SHB0 SZV SZP SZS RTC ST SLD SZO.
    (* sd zero,0(sp) *)
    zstep.
    lazymatch goal with MU : munch [(sp + -48, sp + -40)] m ?m1 |- _ =>
      unfold id in Vh, Hh; destruct Hh as (SHB0 & SZV & SZP & SZS & RTC & ST & SLD);
      assert (V : VAT psegs m1 vA vc)
        by (unfold VAT in *; eapply rw_cells_transport; [exact Vh| exact MU| exact WMs|]; rewrite vcells_size;
            cbn [disjoint_from]; unfold VSIZE in *; repeat split; lia);
      assert (SHB1 : shbase_ok psegs m1)
        by (destruct SHB0 as [GOT SHV]; split; (eapply rw_cells_transport; [eassumption| exact MU| exact WMs|]);
            unfold ShadowA.A_SHGOT, ShadowA.A_SHVAR; cbn [disjoint_from cells_size csize]; unfold HIGHMEM_LO in *;
            repeat split; lia);
      assert (SZV1 : shz0 psegs m1 vA VSIZE)
        by (eapply A_u32.shz0_munch; [| | | exact BANDs| exact SZV| exact MU]; unfold amem_rng, SHB, VSIZE in *; lia);
      assert (SZP1 : shz psegs m1 (mv_prog v0) (mv_prog_len v0))
        by (eapply A_u32.shz_munch; [| | | exact BANDs| exact SZP| exact MU]; unfold amem_rng, SHB in *; lia);
      assert (SZS1 : stk_shz0 psegs m1 sp (48 + 4096))
        by (unfold stk_shz0 in *; eapply A_u32.shz0_munch; [| | | exact BANDs| exact SZS| exact MU]; lia);
      assert (SZO1 : shz0 psegs m1 (sp + -48) 8)
        by (unfold stk_shz0 in SZS1; apply (ShadowKitA.shz0_sub psegs m1 (sp - (48 + 4096)) (48 + 4096));
            [lia| lia| lia| lia| lia| exact SZS1]);
      assert (RTC1 : RtCellsA.rt_cellsA m1)
        by (eapply A_hclearA.rt_cellsA_munch; [exact RTC| exact MU| exact WMs|]; intros x Hx; unfold A_hclearA.A_rt_pages in Hx; cbn [outside];
            clear - Hx VIM HM DIM DAM RV RPg LOA LOs; unfold amem_rng, SHB, HIGHMEM_LO, VSIZE, STG_STACK in *; repeat split; try exact I; lia);
      assert (ST1 : stk psegs m1 lo (sp + -48))
        by (eapply stk_transport_disjoint; [exact ST| exact MU| exact WMs|]; cbn [disjoint_from]; repeat split; lia);
      assert (SLD1 : A_stgTA.sliceS RNG m1 D cap)
        by (eapply A_stgTA.sliceS_munch; [exact SLD| exact MU| exact WMs| lia| unfold amem_rng, SHB in DAM; lia| exact BANDs])
    end.
    clear Vh SHB0 SZV SZP SZS RTC ST SLD.
    (* mv a2,sp ; mv a0,s2 ; mv a1,a3 ; jal dsl_hget *)
    zstep. zstep. zstep. zstep.
    lazymatch goal with MU : munch [(sp + -48, sp + -40)] m ?m1 |- _ => rename MU into MUs1; set (m1' := m1) in * end.
    eapply evtF_cut.
    { eapply (A_hgetA.dsl_hget_specA RNG (sp + -48) vA (sp + -48) (wz 0) vc P kind lo m1' F fc);
        [ exact V | rewrite EPG; exact PB | exact MI | exact PRE | exact KR | exact OC | clear - SP16; Z.div_mod_to_equations; lia
        | unfold VSIZE in *; lia | right; lia | rewrite EPG, EPL; lia | exact ST1 | lia | exact LOA | unfold VSIZE in *; lia
        | rewrite EPG, EPL; lia | rewrite EPL; exact PLP | exact SHB1 | exact SZV1 | rewrite EPG, EPL; exact SZP1 | exact SZO1
        | exact RV | rewrite EPG, EPL; exact RPg | unfold amem_rng, HIGHMEM_LO in *; right; lia | exact VIM
        | unfold HIGHMEM_LO in *; lia
        | eapply rng_sub; [exact FST| lia| lia] | exact FIMG | exact FV | exact FVS
        | rewrite EPG, EPL; exact FP | rewrite EPG, EPL; exact FPS
        | eapply rng_sub; [exact FST| lia| lia]
        | eapply rng_sub; [exact FSTS| unfold shadow_of; rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8;
                                       Z.div_mod_to_equations; lia
                          | unfold shadow_of; rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8;
                            Z.div_mod_to_equations; lia] ]. }
    intros ms' POST.
    destruct POST as (z11 & z12 & z13 & z14 & z15 & z16 & z17 & m2 & -> & MU2 & WM2 & MI2 & V2 & PB2 & ST2 & OC2
                      & SHB2 & SZV2 & SZP2 & SZO2).
    lazymatch goal with |- evtF _ _ _ (MS _ _ (ret_pc (Z_to_bv 64 ?k')) _ _ _ _) =>
      replace (ret_pc (Z_to_bv 64 k')) with (Z_to_bv 64 k') by (symmetry; apply ret_pc_even; [lia| reflexivity]) end.
    rewrite EPG in PB2. rewrite EPG, EPL in SZP2.
    (* the facts at m2 every exit uses *)
    assert (BAND2 : forall x, SHB <= x < HIGHMEM_LO ->
              outside [(vA + 16, vA + 24); (sp + -48, sp + -48 + 8); (sp + -48 - 16, sp + -48)] x).
    { intros x Hx. cbn [outside]. unfold amem_rng, SHB, HIGHMEM_LO, VSIZE in *. repeat split; try exact I; lia. }
    assert (MU02 : munch (stgW sp vA D cap) m0 m2).
    { eapply munch_trans; [exact MU0|]. eapply munch_weaken; [| exact MU2].
      intros x Hx. unfold stgW, STG_STACK in Hx. cbn [outside] in Hx |- *. destruct Hx as (H1 & H2 & H3 & H4 & _).
      repeat split; try exact I; lia. }
    assert (WM02 : wmono psegs m0 m2) by (eapply wmono_trans; [exact WM0| exact WM2]).
    assert (MUm2 : munch [(vA + 16, vA + 24); (sp + -48 - 16, sp + -40)] m m2).
    { eapply munch_trans; [eapply munch_weaken; [| exact MUs1]| eapply munch_weaken; [| exact MU2]];
        intros x Hx; cbn [outside] in Hx |- *; destruct Hx as (H1 & H2 & _); repeat split; try exact I; lia. }
    assert (WMm2 : wmono psegs m m2) by (eapply wmono_trans; [exact WMs| exact WM2]).
    assert (BANDm : forall x, SHB <= x < HIGHMEM_LO -> outside [(vA + 16, vA + 24); (sp + -48 - 16, sp + -40)] x).
    { intros x Hx. cbn [outside]. unfold amem_rng, SHB, HIGHMEM_LO, VSIZE in *. repeat split; try exact I; lia. }
    assert (SZS2 : stk_shz0 psegs m2 sp (48 + 4096)).
    { unfold stk_shz0 in *. eapply A_u32.shz0_munch; [| | | exact BAND2| exact SZS1| exact MU2]; lia. }
    assert (SLD2 : A_stgTA.sliceS RNG m2 D cap).
    { eapply A_stgTA.sliceS_munch; [exact SLD1| exact MU2| exact WM2| lia| unfold amem_rng, SHB in DAM; lia| exact BAND2]. }
    assert (FS2 : rw_cells psegs m2 (sp + -40) [C8 x19; C8 x18; C8 x9; C8 x8; C8 x1]).
    { eapply rw_cells_transport; [exact FS| exact MU2| exact WM2|]. cbn [disjoint_from cells_size csize Nat.add].
      unfold VSIZE in *. repeat split; lia. }
    assert (ST2' : stk psegs m2 lo (sp - 48)) by (replace (sp - 48) with (sp + -48) by lia; exact ST2).
    assert (DC2 : rw_cells psegs m2 D [CB (Z.to_nat cap) junkc]).
    { eapply rw_cells_transport; [exact DC| exact MU2| exact WM2|]. cbn [disjoint_from cells_size csize].
      rewrite Nat.add_0_r, Z2Nat.id by lia. unfold VSIZE in *. repeat split; lia. }
    assert (RTC2 : RtCellsA.rt_cellsA m2).
    { eapply A_hclearA.rt_cellsA_munch; [exact RTC1| exact MU2| exact WM2|]; intros x Hx; unfold A_hclearA.A_rt_pages in Hx; cbn [outside];
        clear - Hx VIM HM DIM DAM RV RPg LOA LOs; unfold amem_rng, SHB, HIGHMEM_LO, VSIZE, STG_STACK in *; repeat split; try exact I; lia. }
    pose proof (u8_pre_next vA vc P PRE) as PRE2.
    unfold hget_resS in K. cbv zeta in K.
    revert K OC2 HS.
    destruct (hget_res vc P kind) as [[[k p] n]|] eqn:HR; cbn [hget_p hget_n]; intros K OC2 HS.
    (* the frame at m2 with the out slot as bytes *)
    all: lazymatch type of OC2 with rw_cells _ _ _ [C8 ?w] =>
           assert (FR2 : rw_cells psegs m2 (sp - 48) [CB 8 (le8 w); C8 x19; C8 x18; C8 x9; C8 x8; C8 x1])
             by (apply (proj2 (Startup_kit.rw_cells_app psegs m2 (sp - 48) [CB 8 (le8 w)] _)); split;
                 [replace (sp - 48) with (sp + -48) by lia; exact (A_stgTA.rw_cells_C8_CBS _ _ _ OC2)
                 | cbn [cells_size csize]; replace (sp - 48 + Z.of_nat 8) with (sp + -40) by lia; exact FS2]) end.
    all: destruct (SLD2 D cap ltac:(lia) ltac:(lia) ltac:(lia)) as (SHD & _ & RDD & _).
    (* beqz a0 *)
    all: zstep.
    2: (try first [brF_t Bx; try clear Bx | if_true]; stg_fill_exit).
    destruct (Z.eq_dec p 0) as [P0|PN].
    - (* a hit with a null payload pointer: the filler *)
      subst p. first [brF_t Bx; try clear Bx | if_true]. rewrite Z.eqb_refl in K. stg_fill_exit.
    - destruct (HS k p n eq_refl PN) as (HB & HL & HP0 & HPL & HSEP & HSV & HSL). pose proof (bytes_at_bound _ _ _ _ HB) as HBB.
      replace (p =? 0) with false in K by (symmetry; apply Z.eqb_neq; exact PN).
      first [brF_f Bx; try clear Bx | if_false].
      assert (HB2 : bytes_at psegs m2 p hsrc).
      { eapply bytes_at_transport; [exact HB| exact MUm2|]. cbn [disjoint_from]. unfold VSIZE in *. repeat split; lia. }
      assert (HSL2 : A_stgTA.sliceS RNG m2 p n).
      { eapply A_stgTA.sliceS_munch; [exact HSL| exact MUm2| exact WMm2| lia| lia| exact BANDm]. }
      (* mv a1,a0 ; ld a0,0(sp) ; bltu s0,a0 *)
      zstep. zstep. zstep.
      destruct (Z_lt_dec cap n) as [LT|GE].
      + (* cap < n: the copy of cap bytes *)
        first [brF_t Bx; try clear Bx | if_true].
        rewrite Z.min_r in K by lia.
        set (bs := firstn (Z.to_nat cap) hsrc) in *.
        assert (LBS : Z.of_nat (length bs) = cap) by (subst bs; rewrite length_firstn; lia).
        pose proof (A_stgTA.bytes_at_firstnS _ _ _ (Z.to_nat cap) HB2) as SRC. fold bs in SRC.
        destruct (HSL2 p cap ltac:(lia) ltac:(lia) ltac:(lia)) as (SHP & AWP & RP & WSP).
        destruct (SLD2 D cap ltac:(lia) ltac:(lia) ltac:(lia)) as (SHQ & AWQ & RQ & WSQ).
        rewrite <- LBS in SHP, AWP, RP, WSP, SHQ, AWQ, RQ, WSQ.
        replace (wz cap) with (wz (Z.of_nat (length bs))) by (rewrite LBS; reflexivity).
        replace (sp + -48) with (sp - 48) by lia.
        eapply stg_copy2A with (junkc := junkc); stg_close.
      + first [brF_f Bx; try clear Bx | if_false].
        (* mv s0,a0 ; bnez a0 *)
        zstep. zstep.
        destruct (Z.eq_dec n 0) as [N0|NN].
        * (* an empty payload: s0 := 0 ; the epilogue *)
          first [brF_f Bx; try clear Bx | if_false].
          zstep. zstep.
          rewrite N0 in K. rewrite Z.min_l in K by lia. change (Z.to_nat 0) with 0%nat in K. cbn [firstn] in K.
          replace (wz 0) with (wz (Z.of_nat (@length byte []))) by reflexivity.
          replace (sp + -48) with (sp - 48) by lia.
          eapply stg_epi2A; [exact K| lia| exact FST| exact ST2'| exact MI2| exact FR2| exact V2| exact PB2
                            | apply A_stgTA.bytes_at_nilS; lia | exact MU02| exact WM02| exact SHB2| exact SZV2| exact SZP2
                            | unfold STG_STACK; exact SZS2].
        * (* the copy of the whole payload *)
          first [brF_t Bx; try clear Bx | if_true].
          rewrite Z.min_l in K by lia. rewrite firstn_all2 in K by lia.
          set (bs := hsrc) in *.
          assert (LBS : Z.of_nat (length bs) = n) by (subst bs; lia).
          destruct (HSL2 p n ltac:(lia) ltac:(lia) ltac:(lia)) as (SHP & AWP & RP & WSP).
          destruct (SLD2 D n ltac:(lia) ltac:(lia) ltac:(lia)) as (SHQ & AWQ & RQ & WSQ).
          rewrite <- LBS in SHP, AWP, RP, WSP, SHQ, AWQ, RQ, WSQ.
          pose proof HB2 as SRC.
          replace (wz n) with (wz (Z.of_nat (length bs))) by (rewrite LBS; reflexivity).
          replace (sp + -48) with (sp - 48) by lia.
          eapply stg_copy2A with (junkc := junkc); stg_close.
  Qed.
End StgGA.
