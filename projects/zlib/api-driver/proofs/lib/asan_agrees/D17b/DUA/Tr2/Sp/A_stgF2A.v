(*                      (claim             ,                C2): r2 port of         D17b/DUA/Sp/A_stgF2A.v (replay 0), names kept;
   relabel_a1 +                      (RSEG page bound seg1_lo + 0x1000; r2 twins of A_u16 / H_hput) + repath_a1. *)
(* reloc14 b1b0ee694d546ce27aafe86dab28814a *)
(*         (ASan stage site,           ): stage_bytes' filler path on the dsl ASan image (P_stage's stageP_fill_path):
   at [a1115] dsl_u16(V) (A_u16f.dsl_u16_specA), n = u16 mod (cap + 1) (remu), n = 0 -> the epilogue, else the loop
   (A_stgFA.tr_fillA) and the jump to the epilogue (A_stgCA.stg_epi2A). The result is H_stage.fill_src. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Dsl Require DslBytes DslState.
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA StackA ShadowWrA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import VmCells.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common Require Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Sp Require Import USpTac. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Sp Require Import U_u8. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Sp Require Import U_u32. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Sp Require Import H_u16. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Sp Require Import H_fill.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Sp Require H_stage.   (* fill_src: image-free, already in the cone (ArmKitM1A) *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import ShadowKitA A_flag.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import A_u16.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_u32 A_u16f A_stgHA A_stgPA A_stgTA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import A_stgCA A_stgFA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA.Sp Require Import FpKitA.   (* LAST: the footprint kit *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation mem := (word -> option byte).
Local Notation wz z := (Z_to_bv 64 z).

(** [slli 48 ; srli 48] of a 16-bit value (P_stage.land16_small) *)
Lemma land16_smallS : forall v, 0 <= v < 65536 -> Z.land v 65535 = v.
Proof. intros v Hv. change 65535 with (Z.ones 16). rewrite Z.land_ones by lia. apply Z.mod_small. lia. Qed.

(** remu on literal words (DU/Sp/U_tr_M.remu_lit', restated) *)
Lemma remu_litS : forall x y, 0 <= x < 2^64 -> 0 < y < 2^64 ->
  mul_div M_REMU (Z_to_bv 64 x) (Z_to_bv 64 y) = Z_to_bv 64 (x mod y).
Proof.
  intros x y Hx Hy. unfold mul_div. rewrite (unsigned_lit y) by lia.
  replace (y =? 0) with false by (symmetry; apply Z.eqb_neq; lia).
  pose proof (Z.mod_pos_bound x y ltac:(lia)) as B.
  apply bv_eq. rewrite bv_modu_unsigned, !unsigned_lit by lia. reflexivity.
Qed.

Section StgF2A.
  Context {rc : runConstT}.
  Variables (Q : machine_state -> Prop) (RNG : footprint) (sp lo vA D cap : Z) (v0 : vmc) (P : list byte) (m0 : mem)
            (F : bvmap 5 word) (fc : bv 32) (x1 x3 x4 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word).
  Local Notation KS res := (stgK Q RNG sp lo vA D cap v0 P m0 F fc x1 x3 x4 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 res).
  Local Notation WS := (stgW sp vA D cap).

  (** the filler path from record [vc] over the same program *)
  Lemma stg_fillA : forall (vc : vmc) (m : mem) (c0 junkc : list byte)
      (y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 x16 x17 y28 y29 y30 y31 : word),
    KS (H_stage.fill_src vc P cap) ->
    u8_pre vA vc P -> mv_prog vc = mv_prog v0 -> mv_prog_len vc = mv_prog_len v0 ->
    VAT psegs m vA vc -> u8ro psegs m (mv_prog v0) P -> mem_inv psegs m ->
    stk psegs m lo (sp - 48) -> rw_cells psegs m (sp - 48) [CB 8 c0; C8 x19; C8 x18; C8 x9; C8 x8; C8 x1] ->
    rw_cells psegs m D [CB (Z.to_nat cap) junkc] ->
    munch WS m0 m -> wmono psegs m0 m ->
    shbase_ok psegs m -> shz0 psegs m vA VSIZE -> shz psegs m (mv_prog v0) (mv_prog_len v0) ->
    stk_shz0 psegs m sp STG_STACK ->
    (* placement *)
    0 <= cap <= 65535 -> lo + STG_STACK <= sp -> ATOP <= lo -> HIGHMEM_LO + STG_STACK <= sp -> sp <= 2 ^ 47 ->
    (sp <= vA \/ vA + VSIZE <= lo) -> amem_rng vA VSIZE -> AddrA.img_hi <= vA ->
    mv_prog v0 + mv_prog_len v0 <= lo -> amem_rng (mv_prog v0) (mv_prog_len v0) -> 0 < mv_prog_len v0 ->
    0 < D -> AddrA.img_hi <= D -> amem_rng D cap -> D + cap <= lo ->
    (vA + VSIZE <= D \/ D + cap <= vA) -> (mv_prog v0 + mv_prog_len v0 <= D \/ D + cap <= mv_prog v0) ->
    (* the buffer the loop stores into: its shadow and footprint *)
    shz psegs m D cap -> rng RNG D cap -> rng RNG (shadow_of D) (Z.of_nat (nshz D cap)) ->
    (* the footprint *)
    rng RNG AddrA.img_lo (AddrA.img_hi - AddrA.img_lo) -> rng RNG lo (sp - lo) ->
    rng RNG vA VSIZE -> rng RNG (shadow_of vA) (Z.of_nat (nshz vA VSIZE)) ->
    rng RNG (mv_prog v0) (mv_prog_len v0) ->
    rng RNG (shadow_of (mv_prog v0)) (Z.of_nat (nshz (mv_prog v0) (mv_prog_len v0))) ->
    evtF psegs RNG Q (MS (mkR y1 (wz (sp - 48)) x3 x4 y5 y6 y7 (wz cap) (wz D) y10 y11 y12 y13 y14 y15 x16 x17
                              (wz vA) (wz SHB) x20 x21 x22 x23 x24 x25 x26 x27 y28 y29 y30 y31)
                         F (wz A_stgHA.A_STG_FILL) fc None m (seg_rom psegs)).
  Proof.
    intros until y31. intros K PRE EPG EPL V PB MI ST FR DC MU0 WM0 SHB0 SZV SZP SZS CAP LOs LOA HM SP47 SEPV RV VIM
      SEPP RPg PLP D0 DIM DAM DLO SEPVD SEPPD SZD FD FDS FIMG FST FV FVS FP FPS.
    pose proof PRE as (WF & AL & VP & VB & PL & PCFE & FEPL & PP & SEP).
    rewrite EPL in PL, FEPL. rewrite EPG in PP. rewrite EPG, EPL in SEP.
    unfold STG_STACK in *. unfold A_stgHA.A_STG_FILL.
    assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
    replace (sp - 48) with (sp + -48) in * by lia.
    (* mv a0,s2 ; jal dsl_u16 *)
    zstep. zstep.
    eapply evtF_cut.
    { eapply (A_u16f.dsl_u16_specA RNG (sp + -48) vA vc P lo m F fc);
        [ exact V | rewrite EPG; exact PB | exact MI | exact PRE | exact ST | lia | exact LOA | unfold VSIZE in *; lia
        | rewrite EPG, EPL; lia | rewrite EPL; exact PLP | exact SHB0 | exact SZV | rewrite EPG, EPL; exact SZP
        | exact RV | rewrite EPG, EPL; exact RPg | exact VIM | eapply rng_sub; [exact FST| lia| lia] | exact FIMG
        | exact FV | exact FVS | rewrite EPG, EPL; exact FP | rewrite EPG, EPL; exact FPS ]. }
    intros ms' POST.
    destruct POST as (z1 & z11 & z12 & z13 & z14 & z15 & z16 & z17 & m2 & -> & MU2 & WM2 & MI2 & V2 & PB2 & ST2
                      & SHB2 & SZV2 & SZP2).
    lazymatch goal with |- evtF _ _ _ (MS _ _ (ret_pc (Z_to_bv 64 ?k')) _ _ _ _) =>
      replace (ret_pc (Z_to_bv 64 k')) with (Z_to_bv 64 k') by (symmetry; apply ret_pc_even; [lia| reflexivity]) end.
    rewrite EPG in PB2. rewrite EPG, EPL in SZP2.
    pose proof (u16_bounds (mv_frame_end vc) P (mv_pc vc) PCFE) as [U16R PC1R].
    change (fst (u16_fun (mv_frame_end vc) P (mv_pc vc))) with (u16_val vc P) in U16R.
    change (snd (u16_fun (mv_frame_end vc) P (mv_pc vc))) with (u16_pc vc P) in PC1R.
    (* addi s0,s0,1 ; slli 48 ; srli 48 ; remu *)
    zstep. zstep. zstep. zstep.
    rewrite (land16_smallS (u16_val vc P)) by lia. rewrite remu_litS by lia.
    pose proof (Z.mod_pos_bound (u16_val vc P) (cap + 1) ltac:(lia)) as NB.
    remember (u16_val vc P mod (cap + 1)) as n eqn:En.
    (* what dsl_u16 changed lies inside the stage's write set, apart from the shadow band *)
    assert (BAND2 : forall x, SHB <= x < HIGHMEM_LO -> outside [(vA + 16, vA + 24); (sp + -48 - 16, sp + -48)] x).
    { intros x Hx. cbn [outside]. unfold amem_rng, SHB, HIGHMEM_LO, VSIZE in *. repeat split; try exact I; lia. }
    assert (MU02 : munch WS m0 m2).
    { eapply munch_trans; [exact MU0|]. eapply munch_weaken; [| exact MU2].
      intros x Hx. unfold stgW, STG_STACK in Hx. cbn [outside] in Hx |- *. destruct Hx as (H1 & H2 & H3 & H4 & _).
      repeat split; try exact I; lia. }
    assert (WM02 : wmono psegs m0 m2) by (eapply wmono_trans; [exact WM0| exact WM2]).
    assert (SZS2 : stk_shz0 psegs m2 sp (48 + 4096)).
    { unfold stk_shz0 in *. eapply A_u32.shz0_munch; [| | | exact BAND2| exact SZS| exact MU2]; lia. }
    assert (FR2 : rw_cells psegs m2 (sp - 48) [CB 8 c0; C8 x19; C8 x18; C8 x9; C8 x8; C8 x1]).
    { replace (sp - 48) with (sp + -48) by lia. eapply rw_cells_transport; [exact FR| exact MU2| exact WM2|].
      cbn [disjoint_from cells_size csize Nat.add]. unfold VSIZE in *. repeat split; lia. }
    assert (ST2' : stk psegs m2 lo (sp - 48)) by (replace (sp - 48) with (sp + -48) by lia; exact ST2).
    assert (DC2 : rw_cells psegs m2 D [CB (Z.to_nat cap) junkc]).
    { eapply rw_cells_transport; [exact DC| exact MU2| exact WM2|]. cbn [disjoint_from cells_size csize].
      rewrite Nat.add_0_r, Z2Nat.id by lia. unfold VSIZE in *. repeat split; lia. }
    (* beqz s0 *)
    zstep.
    destruct (Z.eq_dec n 0) as [N0|NP].
    - (* nothing to fill: the epilogue *)
      first [brF_t Bx; try clear Bx | if_true].
      assert (FS : H_stage.fill_src vc P cap = ([], set_pc vc (u16_pc vc P))).
      { unfold H_stage.fill_src. rewrite <- En, N0. reflexivity. }
      rewrite FS in K.
      replace (wz n) with (wz (Z.of_nat (@length byte []))) by (rewrite N0; reflexivity).
      replace (sp + -48) with (sp - 48) by lia.
      eapply stg_epi2A; [exact K| lia| exact FST| exact ST2'| exact MI2| exact FR2| exact V2| exact PB2
                        | apply A_stgTA.bytes_at_nilS; lia | exact MU02| exact WM02| exact SHB2| exact SZV2| exact SZP2
                        | unfold STG_STACK; exact SZS2].
    - first [brF_f Bx; try clear Bx | if_false].
      assert (SZD2 : shz psegs m2 D cap).
      { eapply A_u32.shz_munch; [| | | exact BAND2| exact SZD| exact MU2]; unfold amem_rng, SHB in DAM; lia. }
      (* addi a0,s2,168 ; lui a1 ; srl a2,a0,3 ; add a2,a2,s3 ; addi a3,a1,-739 ; mv a1,s1 ; mv a4,s0 *)
      zstep. zstep. zstep. zstep. zstep. zstep. zstep.
      assert (VB47 : 0 <= vA /\ vA + 648 <= 2 ^ 47) by (unfold amem_rng, SHB, VSIZE in RV; lia).
      replace (Z.land (vA + 168) 18446744073709551615) with (vA + 168)
        by (change 18446744073709551615 with (Z.ones 64); rewrite Z.land_ones by lia; rewrite Z.mod_small; [reflexivity| lia]).
      shr3_lit vA 168.
      replace (Z.shiftr vA 3 + 21 + SHB) with (Z.shiftr vA 3 + SHB + 21) by lia.
      replace (Z_to_bv 64 D) with (Z_to_bv 64 (D + 0)) by (f_equal; lia).
      (* D's first n bytes, and the rest *)
      pose proof (rw_cells_split_CB psegs m2 D [] (Z.to_nat cap) junkc [] [Z.to_nat n; (Z.to_nat cap - Z.to_nat n)%nat]
                    DC2 ltac:(cbn [sum_nat]; lia)) as DCs.
      cbn [mk_CB_cells app] in DCs.
      pose proof (proj1 (Startup_kit.rw_cells_app psegs _ _ [_] _) DCs) as [DClo DChi]. clear DCs.
      pose proof DClo as [[DW _] _]. cbn in DW. destruct DW as [DL _].
      pose proof (rw_cells_of_u8arr _ _ _ _ (u8arr_of_rw_cells _ _ _ _ _ DClo)) as BS. clear DClo DChi.
      set (bs := firstn (Z.to_nat n) junkc) in *.
      assert (LB : Z.of_nat (length bs) = n) by lia.
      set (vc' := set_pc vc (u16_pc vc P)) in *.
      assert (WFc : vmc_wf vc') by (subst vc'; apply u16_wf; assumption).
      eapply (tr_fillA (Z.to_nat n) Q RNG vA D 0 n cap n bs vc');
        [ exact AL | exact VIM | exact RV | exact V2 | exact WFc | exact MI2 | exact BS | exact D0 | exact LB | lia
        | exact DAM | exact DIM | unfold VSIZE in *; lia | lia | lia | lia | exact SZV2 | exact SZD2 | exact FV | exact FVS
        | eapply rng_sub; [exact FD| lia| lia] | exact FDS |].
      intros m' y15' y16' y17'.
      rewrite (fillw_fbS (Z.to_nat n) 0 (mv_rng vc') bs ltac:(lia) ltac:(lia)).
      cbn [Z.to_nat firstn app].
      rewrite skipn_all2 by lia. rewrite app_nil_r.
      intros V' BS' MU' WM' MI'.
      set (staged := map (Z_to_bv 8) (fb_list (Z.to_nat n) (mv_rng vc'))) in *.
      assert (LS : length staged = Z.to_nat n) by (subst staged; rewrite length_map, fb_list_length; reflexivity).
      assert (FS : H_stage.fill_src vc P cap = (staged, set_rng vc' (fb_last (Z.to_nat n) (mv_rng vc')))).
      { unfold H_stage.fill_src. cbv zeta. rewrite <- En. replace (n =? 0) with false by (symmetry; apply Z.eqb_neq; exact NP).
        reflexivity. }
      rewrite FS in K.
      (* what the loop changed: D's first n bytes and V's rng word *)
      assert (BAND3 : forall x, SHB <= x < HIGHMEM_LO -> outside [(D, D + n); (vA + 168, vA + 176)] x).
      { intros x Hx. cbn [outside]. unfold amem_rng, SHB, HIGHMEM_LO, VSIZE in *. repeat split; try exact I; lia. }
      assert (DB' : bytes_at psegs m' D staged).
      { destruct BS' as [[_ BB] _]. cbn [cells_bytes cbytes] in BB. rewrite app_nil_r in BB. exact BB. }
      (* j epilogue *)
      zstep.
      replace (wz n) with (wz (Z.of_nat (length staged))) by (rewrite LS; f_equal; lia).
      replace (sp + -48) with (sp - 48) by lia.
      eapply stg_epi2A; [exact K| lia| exact FST| | exact MI'| | exact V'| | exact DB' | | | | | |].
      + eapply stk_transport_disjoint; [exact ST2'| exact MU'| exact WM'|]. cbn [disjoint_from].
        unfold VSIZE in *. repeat split; lia.
      + eapply rw_cells_transport; [exact FR2| exact MU'| exact WM'|]. cbn [disjoint_from cells_size csize Nat.add].
        unfold VSIZE in *. repeat split; lia.
      + unfold u8ro in *. eapply bytes_at_transport; [exact PB2| exact MU'|]. rewrite PL. cbn [disjoint_from].
        unfold VSIZE in *. repeat split; lia.
      + eapply munch_trans; [exact MU02|]. eapply munch_weaken; [| exact MU'].
        intros x Hx. unfold stgW, STG_STACK in Hx. cbn [outside] in Hx |- *. destruct Hx as (H1 & H2 & H3 & H4 & _).
        repeat split; try exact I; lia.
      + eapply wmono_trans; [exact WM02| exact WM'].
      + destruct SHB2 as [GOT SHV]. split.
        * eapply rw_cells_transport; [exact GOT| exact MU'| exact WM'|]. unfold ShadowA.A_SHGOT. cbn [disjoint_from cells_size csize].
          repeat split; lia.
        * eapply rw_cells_transport; [exact SHV| exact MU'| exact WM'|]. unfold ShadowA.A_SHVAR. cbn [disjoint_from cells_size csize].
          repeat split; lia.
      + eapply A_u32.shz0_munch; [| | | exact BAND3| exact SZV2| exact MU']; unfold VSIZE; lia.
      + eapply A_u32.shz_munch; [| | | exact BAND3| exact SZP2| exact MU']; unfold amem_rng, SHB in RPg; lia.
      + unfold stk_shz0, STG_STACK in *. eapply A_u32.shz0_munch; [| | | exact BAND3| exact SZS2| exact MU']; lia.
  Qed.
End StgF2A.
