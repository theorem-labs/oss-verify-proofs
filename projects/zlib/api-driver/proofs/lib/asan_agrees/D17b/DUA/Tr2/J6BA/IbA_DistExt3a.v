(*         (ZIB_A DIST,           ;          , g-residue's cut       ): a distance symbol's tail over the walk's
   relation on the dsl ASan image (the twin of                 's ds_off; g-residue's IbA_LenExt3a.ds_lxA for the
   offset): from ds_E with op & 64 = 0 (a3 = op, a4 = val): offset = val, extra = op & 15 (state + 112 / + 116; frame
   336 := offset's shadow address; IbA_DistExt1a.dx_entry), NEEDBITS(extra) (IbA_DistExt2a.dx_loop) and offset +=
   BITS(extra) (IbA_DistExt1a.dx_add), to the too-far check dist_F (a2 = &offset); or a dry input at in(), which
   answers 0 (in() has nothing left) and goes on to inf_leave. The model is back_extra_am addO (J6BP/IbA_Dist0p, P's
   model lemmas) on dsxw, the state with offset = val and extra = op & 15 (IbA_Dist0p.tail_x's).
   zlib 1.4 (G, subagent of           ,           ): the registers are IBFIX and IbA_Sto6a.IBVARS3S; s10 (x26) is
   the in() pointer; s4 (x20) holds the shadow address of state->length (1.3.1 kept it in a frame slot): a premise,
   and dsF_post gives it back; frame 344 holds the shadow address of &extra (unit-d's lxA_post). The dry-input leave
   is dx_null_leave here: the site's return path reloads a3, so IbIn6a.ib_in_null_at does not apply. ds_offA also
   carries put's spill cell FA + 296 to dist_F (dsF_post): MATCH's head loads put from it. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState InflateArms InfBack InflateGarbBase.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Segs6a ShadowE1.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.J6S Require Import InflMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require ZArmsGen.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6BP Require Import IbA_LenSym0p IbA_Dist0p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6BP Require IbA_LenSym5p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbCtx6a IbLib6a IbMem6a IbIn6a IbPull6a IbWin6a IbFp6a IbFscr6a IbA_Sto6a IbA_DistPre IbA_DistSym2a IbA_DistExt1a IbA_DistExt1b IbA_DistExt2a.
Import ListNotations.
Local Open Scope Z_scope.
#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac lia_nd := first [ (repeat match goal with H : _ \/ _ |- _ => clear H end; lia) | lia ].

(* IbA_LenExt3a's tactics *)
Local Ltac keepr :=
  repeat match goal with
  | H : forall q, @?P q -> getr ?R' q = getr ?R q |- context [getr ?R' ?r] => rewrite (H r) by reflexivity
  end.
Local Ltac fsl Hfr :=
  apply (ib_fslot _ _); [exact Hfr | unfold ib_fslots; cbn [In]; repeat (first [left; reflexivity | right])].
Local Ltac mfc :=
  split; [intros ? ?; repeat apply wbytes_grows; assumption|];
  intros ? ? ? ? ? ? ? ? ?; rewrite !wbytes_inside; rewrite ?length_Z_to_le_bytes;
  first [reflexivity | cbn [Z.of_nat Pos.of_succ_nat Pos.succ]; lia_nd].

(* offset = val and extra = op & 15 in the state (IbA_Dist0p.tail_x's argument) *)
Definition dsxw (h : Z) (w : iw) : iw :=
  wset_s w (iset_extra (iset_offset (w_s w) (code_val h)) (Z.land (code_op h) 15)).

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.
(* A08 speed kit v1 (            , shared with         ): TEXT-LOCAL symexF access-goal fast path, word for word the
   replay-free         IbA_Cl1a.v hooks (its l.41-83). Profile of IbA_DistSym2a.ds_link (round p6): symexF_acc 60% of the
   sentence (250 calls, every rng fact tried with lia). The hooks try only the rng fact whose base occurs in the address. *)
Local Ltac symexF_acc_hook0 ::=
  lazymatch goal with
  | |- acc_in _ (zw (shadow_of _), _) => rewrite ShadowSym.shadow_of_div; symexF_acc_div
  | |- acc_in _ (zw ?E, _) =>
      lazymatch E with
      | context [zaluw] => idtac
      | ?X / 2 ^ 3 + ?c =>
          lazymatch goal with
          | |- acc_in ?RNG (_, ?n) =>
              match goal with
              | H : rng RNG (?P / 2 ^ 3 + c) ?len |- _ =>
                  lazymatch X with context [P] => idtac end;
                  apply (rng_acc_litZ RNG (P / 2 ^ 3 + c) len E n (Z.of_nat n));
                    [exact H | reflexivity | lia | Z.div_mod_to_equations; lia]
              end
          end
      | _ =>
          lazymatch goal with
          | |- acc_in ?RNG (_, ?n) =>
              match goal with
              | H : rng RNG ?lo ?len |- _ =>
                  lazymatch E with context [lo] => idtac end;
                  apply (rng_acc_litZ RNG lo len E n (Z.of_nat n)); [exact H | reflexivity | lia | lia]
              end
          end
      end
  end.
Local Ltac symexF_acc_hook ::=
  lazymatch goal with
  | |- acc_in ?RNG (zw (?X / 2 ^ 3 + ?c), ?n) =>
      match goal with
      | H : rng RNG (?P / 2 ^ 3 + c) ?len |- _ =>
          apply (rng_acc_litZ RNG (P / 2 ^ 3 + c) len (X / 2 ^ 3 + c) n (Z.of_nat n));
            [exact H | reflexivity | lia | Z.div_mod_to_equations; lia]
      end
  | |- acc_in ?RNG (zw ?E, ?n) =>
      match goal with
      | H : rng RNG ?lo ?len |- _ => apply (rng_acc_litZ RNG lo len E n (Z.of_nat n)); [exact H | reflexivity | lia | lia]
      end
  end.
Section Dx.
  Variable v : ibcv.
  Hypothesis C : ibctx v.
  Variable RNG : footprint.
  Hypothesis FP : IBFP v RNG.
  Local Abbreviation S := (bc_S v). Local Abbreviation FA := (fa_of (bc_sp v)).
  Local Abbreviation NF := (bc_NF v). Local Abbreviation CP := (bc_CP v). Local Abbreviation W := (bc_W v).
  Local Abbreviation CSP := (bc_CSP v).
  Local Abbreviation WN := (bc_WN v).
  Local Ltac zl := cbn [Z.of_nat Pos.of_succ_nat Pos.succ] in *; lia.

  (** the store of offset at state+96 (IbA_LenExt3a.ibmem_extst's, at +96) *)
  Lemma ibmem_offst : forall (b : ibst) (w' : iw) (I0 : Z) (M : word -> option byte) (x : Z),
    IBMEM v b I0 M -> w_s w' = iset_offset (w_s (b_w b)) x ->
    ir_put (w_r w') = ir_put (w_r (b_w b)) -> ir_next (w_r w') = ir_next (w_r (b_w b)) ->
    ir_have (w_r w') = ir_have (w_r (b_w b)) -> ic_input (w_c w') = ic_input (w_c (b_w b)) ->
    IBMEM v (bset_w b w') I0 (wbytes M (zw (S + 112)) (Z_to_le_bytes 4 x)).
  Proof using C.
    intros b w' I0 M x HM Ews Ep En Eh Ei.
    pose proof (bx_S v C) as (CS1 & CS2 & CS3). pose proof (bx_ZP v C) as (CZ1 & CZ2 & CZ3).
    pose proof (bx_W v C) as (CW1 & CW2 & CW3).
    set (M' := wbytes M (zw (S + 112)) (Z_to_le_bytes 4 x)).
    assert (HA : agree_out [(S + 112, 4)] M M').
    { apply agree_out_wbytes; [apply agree_out_refl | lia | rewrite length_Z_to_le_bytes; lia |].
      intros y Hy. cbn [in_franges]. rewrite length_Z_to_le_bytes in Hy. cbn in Hy. lia. }
    apply (ibmem_sstore v b w' I0 M M' C HM (fun y Hy => wbytes_grows _ _ _ y Hy)).
    - intros y Hy _. apply HA. cbn [in_franges]. lia.
    - rewrite Ews. apply (sf_gen v C (w_s (b_w b)) _ M M' _ (ibmem_sf v b I0 M HM) HA); try reflexivity.
      + intros a n H y Hy Hin. cbn [in_franges] in Hin. lia.
      + cbn [iset_offset is_window]. pose proof (bm_win _ _ _ _ HM) as Wc. pose proof (bx_d_SW v C).
        eapply cells_agree_out; [exact HA | | lia | lia | lia | exact Wc].
        intros y Hy Hin. cbn [in_franges] in Hin. lia.
    - destruct (bm_zs _ _ _ _ HM) as ((ma & Cm) & _). exists ma. pose proof (bx_d_ZS v C).
      eapply cell_agree_out; [exact HA | | lia | zl | exact Cm].
      intros y Hy Hin. cbn [in_franges] in Hin. zl.
    - exact Ep.
    - exact En.
    - exact Eh.
    - exact Ei.
  Qed.

  (** in() answered nothing at the offset's NEEDBITS (zlib 1.4): the site's return path reloads a3 from frame 344
      before the test (IbA_DistExt1b.dx_ret_null), so IbIn6a.ib_in_null_at, whose return path may change s5 only,
      does not apply; this is its proof with the site's own return path (as unit-d's IbA_LenExt3a.lx_null_leave).
      IBFIX set (          ): the premise and the post are IBFIX: the stub + 0x2720 does not write s6. *)
  Lemma dx_null_leave : forall (bx : ibst) (w : iw) (I : Z) (R : bvmap 5 word) (M : word -> option byte) (SX : Z),
    IBMEM v (bset_w bx w) I M -> IBFIX v R -> ir_have (w_r w) = 0 ->
    cell s6a_segs M (FA + 392) 8 (ir_left (w_r w)) -> cell s6a_segs M (FA + 344) 8 SX -> 0 <= SX < 2 ^ 60 ->
    getr R 10 = zw CP -> getr R 11 = zw (NF + 32) -> getr R 1 = zw dx_R ->
    snd (ZArmsGen.ib_in (b_i bx)) = [] -> zlength (snd (b_i bx)) < 2 ^ 31 ->
    exists R' M', mstepsF s6a_segs RNG (mkst R (zw AddrA.f_ib_in) M s6a_rom) (mkst R' (zw pcb_leave) M' s6a_rom)
      /\ lxA_leave_post v bx w M R' M'.
  Proof using C FP.
    intros bx w I R M SX HM HF Hh0 CL C344 HSX G10 G11 G1 Hn Hz.
    pose proof (bx_NF v C) as (CNF1 & CNF2 & CNF3). pose proof (bx_CSP v C) as (CC'1 & CC'2 & CC'3).
    pose proof (bx_sp v C) as (Csp1 & Csp2 & Csp3 & Csp4).
    pose proof (fa_of_bounds (bc_sp v)) as (Fa1 & Fa2).
    pose proof HF as (F2 & F8 & F9 & F23 & F24 & F3 & F4 & F22).
    destruct (in_null_call v C RNG FP dx_R bx w I R M dx_R_ret HM F2 G10 G11 G1 Hn Hz) as (R2 & MS2 & R2_10 & FR2).
    set (M1 := wbytes M (zw (CSP - 8)) (Z_to_le_bytes 8 (bv_unsigned (zw dx_R)))) in *.
    pose proof (bx_d_fC v C) as DfC. pose proof (bx_d_fN v C) as DfN.
    unfold IB_CSTK, IB_NFR, IB_SAVE in *.
    assert (C344' : cell s6a_segs M1 (FA + 344) 8 SX).
    { subst M1. apply cell_write_other; [exact C344 | ..];
        rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ]; lia. }
    destruct (dx_ret_null RNG M1 R2 FA SX ltac:(rewrite FR2 by reflexivity; exact F9) R2_10 ltac:(lia) HSX C344'
                (fp_frame472 v RNG FP C)) as (R3 & MS3 & FR3).
    destruct (in_fail_run RNG M1 R3 (NF + 32) ltac:(rewrite FR3, FR2 by reflexivity; exact F23) ltac:(lia)
                ltac:(intros x Hx; apply wbytes_grows, (bm_map_N _ _ _ _ HM); unfold IB_NFR; lia)
                (fp_nfslot v RNG FP))
      as (R4 & MS4 & R4_21 & R4_19 & R4_22 & FR4).
    set (M' := wbytes M1 (zw (NF + 32)) (Z_to_le_bytes 8 0)).
    exists R4, M'.
    split; [exact (mstepsF_trans s6a_segs RNG _ _ _ MS2 (mstepsF_trans s6a_segs RNG _ _ _ MS3 MS4))|].
    unfold lxA_leave_post.
    split.
    { split; [intros x Hx; apply wbytes_grows, wbytes_grows, Hx|].
      intros x X1 X2 X3 X4 X5 X6 X7 X8. subst M' M1.
      rewrite !wbytes_inside; rewrite ?length_Z_to_le_bytes; try reflexivity; unfold IB_CSTK, IB_SAVE, IB_NFR in *; lia. }
    split.
    { subst M'. pose proof (ibmem_cslot v _ I M (CSP - 8) (Z_to_le_bytes 8 (bv_unsigned (zw dx_R))) C HM
                              ltac:(unfold IB_CSTK; lia) ltac:(rewrite length_Z_to_le_bytes; cbn; lia)) as HM1.
      exact (ibmem_null v (bset_w bx w) I M1 Z_BUF_ERROR C HM1). }
    split.
    { unfold IBFIX. rewrite !FR4, !FR3, !FR2 by reflexivity. repeat split; assumption. }
    split.
    { unfold IBVARSL. cbn [set_ret null_in w_r wset_r wset_c irset_ret irset_have irset_next ir_have]. exact R4_21. }
    split.
    { subst M' M1. cbn [set_ret null_in w_r wset_r wset_c irset_ret irset_have irset_next ir_left].
      apply cell_write_other; [apply cell_write_other; [exact CL | ..] | ..];
        rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ]; lia. }
    cbn [set_ret null_in w_r wset_r wset_c irset_ret irset_have irset_next ir_ret]. unfold Z_BUF_ERROR, Z_STREAM_END.
    split; [exact R4_22 | exact R4_19].
  Qed.

  (* at the too-far check: what IbA_DistFar2a.df_armA reads, and the fields its dist_factsA needs *)
  Definition dsF_post (b : ibst) (I0 : Z) (w5 : iw) (M : word -> option byte) (R1 : bvmap 5 word)
             (M1 : word -> option byte) : Prop :=
    ib_mframe v M M1 /\ IBMEM v (bset_w b w5) I0 M1 /\ IBFIX v R1 /\ IBVARS3S w5 R1
    /\ getr R1 26 = zw AddrA.f_ib_in
    /\ getr R1 19 = zw (ir_left (w_r w5)) /\ getr R1 12 = zw (S + 112)
    /\ cell s6a_segs M1 (S + 108) 4 (is_length (w_s w5)) /\ cell s6a_segs M1 (S + 112) 4 (is_offset (w_s w5))
    /\ cell s6a_segs M1 (FA + 336) 8 ((S + 112) / 2 ^ 3 + 2147450880)
    /\ getr R1 20 = zw ((S + 108) / 2 ^ 3 + 2147450880)
    /\ cell s6a_segs M1 (FA + 296) 8 (W + ir_put (w_r w5))
    /\ w_c w5 = w_c (b_w b) /\ ir_put (w_r w5) = ir_put (w_r (b_w b)) /\ ir_left (w_r w5) = ir_left (w_r (b_w b))
    /\ is_mode (w_s w5) = is_mode (w_s (b_w b)) /\ is_wsize (w_s w5) = is_wsize (w_s (b_w b))
    /\ is_whave (w_s w5) = is_whave (w_s (b_w b)) /\ is_window (w_s w5) = is_window (w_s (b_w b))
    /\ is_length (w_s w5) = is_length (w_s (b_w b))
    /\ 1 <= is_offset (w_s w5) <= 32768
    /\ 0 <= ir_hold (w_r w5) < 2 ^ ir_bits (w_r w5) /\ 0 <= ir_bits (w_r w5) < 64
    /\ (forall j, 0 <= j < ir_have (w_r w5) -> 0 <= arr_get (ic_input (w_c w5)) (ir_next (w_r w5) + j) < 256).

  Lemma ds_offA : forall (b : ibst) (I0 : Z) (R : bvmap 5 word) (M : word -> option byte) (h : Z),
    IBMEM v b I0 M -> IBFIX v R -> IBVARS3S (b_w b) R -> getr R 26 = zw AddrA.f_ib_in ->
    getr R 19 = zw (ir_left (w_r (b_w b))) ->
    getr R 11 = zw (Z.land (code_op h) 64) -> getr R 13 = zw (code_op h) -> getr R 14 = zw (code_val h) ->
    Z.land (code_op h) 64 = 0 -> 16 <= code_op h <= 29 -> 1 <= code_val h ->
    code_val h + 2 ^ (code_op h - 16) - 1 <= 32768 ->
    cell s6a_segs M (S + 108) 4 (is_length (w_s (b_w b))) ->
    getr R 20 = zw ((S + 108) / 2 ^ 3 + 2147450880) ->
    cell s6a_segs M (FA + 344) 8 ((S + 116) / 2 ^ 3 + 2147450880) ->
    cell s6a_segs M (FA + 392) 8 (ir_left (w_r (b_w b))) ->
    cell s6a_segs M (FA + 296) 8 (W + ir_put (w_r (b_w b))) ->
    0 <= ir_hold (w_r (b_w b)) < 2 ^ ir_bits (w_r (b_w b)) -> 0 <= ir_bits (w_r (b_w b)) < 64 ->
    (forall j, 0 <= j < ir_have (w_r (b_w b)) ->
               0 <= arr_get (ic_input (w_c (b_w b))) (ir_next (w_r (b_w b)) + j) < 256) ->
    snd (ZArmsGen.ib_in (b_i b)) = [] -> zlength (snd (b_i b)) < 2 ^ 31 ->
    (exists w5 R1 M1, back_extra_am addO (dsxw h (b_w b)) = ARun tt w5
       /\ mstepsF s6a_segs RNG (mkst R (zw ds_E) M s6a_rom) (mkst R1 (zw dist_F) M1 s6a_rom)
       /\ dsF_post b I0 w5 M R1 M1)
    \/ (exists w5 R1 M1, back_extra_am addO (dsxw h (b_w b)) = ALeave w5
       /\ mstepsF s6a_segs RNG (mkst R (zw ds_E) M s6a_rom) (mkst R1 (zw pcb_leave) M1 s6a_rom)
       /\ lxA_leave_post v b w5 M R1 M1).
  Proof using C FP.
    intros b I0 R M h HM HF HV G25 G22 G11 G13 G14 H64 Hop Hv1 Hvx Clen G20 C176 C400 C296 Hh Hb Hin Hn Hz.
    pose proof (bx_sp v C) as (Csp1 & Csp2 & Csp3 & Csp4). pose proof (bx_S v C) as (CS1 & CS2 & CS3).
    pose proof (bx_NF v C) as (CNF1 & CNF2 & CNF3). pose proof (bx_CP v C) as (CC1 & CC2 & CC3).
    pose proof (bx_am v C) as (Am_C & Am_F & Am_N & Am_Z & Am_S & _).
    pose proof (fa_of_bounds (bc_sp v)) as (Fa1 & Fa2). pose proof (bx_d_fN v C) as DfN.
    unfold IB_SAVE, IB_NFR in *.
    assert (S47 : S + 7176 <= 2 ^ 47) by (clear - Am_S; unfold amem_rng, SHB, HIGHMEM_LO in Am_S; lia).
    assert (BX : 0 <= (S + 116) / 2 ^ 3 + 2147450880 < 2 ^ 60)
      by (assert (0 <= (S + 116) / 2 ^ 3 < 2 ^ 57)
            by (split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]); lia).
    assert (AmF : amem_rng FA 472) by (clear - Am_F Fa1 Fa2; unfold amem_rng in *; lia).
    assert (DSF : S + 7176 <= FA \/ FA + 472 <= S)
      by (assert (P : forall x, S <= x < S + 7176 -> ~ (FA <= x < FA + (bc_sp v - FA)))
            by (intros x Hx; pose proof (proj1 (proj2 (bx_d_sS v C x Hx))) as H; lia);
          pose proof (ptw_iv S 7176 FA (bc_sp v - FA) ltac:(lia) ltac:(lia) P); lia).
    pose proof HF as (F2 & F8 & F9 & F23 & F24 & F3 & F4 & F20).
    pose proof HV as (V26 & V18 & V21).
    pose proof (bm_fr _ _ _ _ HM) as Hfr.
    pose proof (bm_sh _ _ _ _ HM) as (_ & _ & ZS & _).
    pose proof (code_val_range h) as Rv. pose proof (code_op_range h) as Rop.
    assert (E15 : Z.land (code_op h) 15 = code_op h - 16).
    { change 15 with (Z.ones 4). rewrite Z.land_ones by lia.
      replace (code_op h) with ((code_op h - 16) + 1 * 2 ^ 4) at 1 by (cbn; lia).
      rewrite Z.mod_add by lia. apply Z.mod_small. cbn. lia. }
    rewrite <- E15 in Hvx.
    destruct (dx_entry M R FA S (code_op h) (code_val h) (ir_bits (w_r (b_w b))) RNG F9 G11 G13 G14 V18 F24
                ltac:(lia) ltac:(lia) ltac:(lia) H64 ltac:(lia) Hb DSF AmF Am_S ZS ltac:(fsl Hfr) C176 ltac:(fsl Hfr)
                ltac:(intros x Hx; apply (bm_map_f _ _ _ _ HM); lia)
                ltac:(intros x Hx; apply (bm_map_S _ _ _ _ HM); lia)
                (fp_frame472 v RNG FP C) (fp_S v RNG FP) (fp_shS v RNG FP C))
      as (R1 & MS1 & R1_10 & R1_12 & R1_13 & FR1).
    unfold dx_mem, dx_target in MS1.
    assert (Hwx_e : is_extra (w_s (dsxw h (b_w b))) = Z.land (code_op h) 15) by reflexivity.
    set (ex := Z.land (code_op h) 15) in *.
    assert (Hex : 0 <= ex <= 13) by lia.
    assert (Px : 1 <= 2 ^ ex) by (change 1 with (2 ^ 0); apply Z.pow_le_mono_r; lia).
    set (wo := wset_s (b_w b) (iset_offset (w_s (b_w b)) (code_val h))).
    set (Mx := wbytes (wbytes (wbytes M (zw (FA + 336)) (Z_to_le_bytes 8 ((S + 112) / 2 ^ 3 + 2147450880))) (zw (S + 112))
                              (Z_to_le_bytes 4 (code_val h))) (zw (S + 116)) (Z_to_le_bytes 4 ex)) in *.
    assert (HMx : IBMEM v (bset_w b (dsxw h (b_w b))) I0 Mx).
    { subst Mx.
      pose proof (ibmem_f336 v C b I0 M ((S + 112) / 2 ^ 3 + 2147450880) HM) as H336.
      pose proof (ibmem_offst b wo I0 _ (code_val h) H336 eq_refl eq_refl eq_refl eq_refl eq_refl) as Ho.
      exact (ibmem_extst v C (bset_w b wo) (dsxw h (b_w b)) I0 _ ex Ho eq_refl eq_refl eq_refl eq_refl eq_refl). }
    assert (MFx : ib_mframe v M Mx) by (subst Mx; mfc).
    assert (Clx : cell s6a_segs Mx (S + 108) 4 (is_length (w_s (b_w b)))) by (subst Mx; cthru).
    assert (C336x : cell s6a_segs Mx (FA + 336) 8 ((S + 112) / 2 ^ 3 + 2147450880)) by (subst Mx; cthru).
    assert (C96x : cell s6a_segs Mx (S + 112) 4 (code_val h)) by (subst Mx; cthru).
    assert (C100x : cell s6a_segs Mx (S + 116) 4 ex) by (subst Mx; cthru).
    assert (C176x : cell s6a_segs Mx (FA + 344) 8 ((S + 116) / 2 ^ 3 + 2147450880)) by (subst Mx; cthru).
    assert (C400x : cell s6a_segs Mx (FA + 392) 8 (ir_left (w_r (b_w b)))) by (subst Mx; cthru).
    assert (C296x : cell s6a_segs Mx (FA + 296) 8 (W + ir_put (w_r (b_w b)))) by (subst Mx; cthru).
    assert (HF1 : IBFIX v R1) by (unfold IBFIX; keepr; exact HF).
    assert (HV1 : IBVARS3S (dsxw h (b_w b)) R1) by (unfold IBVARS3S; cbn [dsxw wset_s w_r]; keepr; exact HV).
    assert (R1_25 : getr R1 26 = zw AddrA.f_ib_in) by (keepr; exact G25).
    assert (R1_20 : getr R1 20 = zw ((S + 108) / 2 ^ 3 + 2147450880)) by (keepr; exact G20).
    assert (R1_22 : getr R1 19 = zw (ir_left (w_r (b_w b)))) by (keepr; exact G22).
    destruct (Z.eq_dec ex 0) as [X0|XN].
    - (* extra = 0: on to the check *)
      left. rewrite (proj2 (Z.eqb_eq ex 0) X0) in MS1. cbv iota in MS1.
      exists (dsxw h (b_w b)), R1, Mx.
      split; [apply bx_zero; rewrite Hwx_e; exact X0|]. split; [exact MS1|].
      split; [exact MFx|]. split; [exact HMx|]. split; [exact HF1|]. split; [exact HV1|]. split; [exact R1_25|].
      split; [exact R1_22|]. split; [exact (R1_12 X0)|].
      split; [exact Clx|]. split; [exact C96x|]. split; [exact C336x|]. split; [exact R1_20|]. split; [exact C296x|].
      do 8 (split; [reflexivity|]).
      split; [cbn [dsxw wset_s w_s iset_extra iset_offset is_offset]; rewrite X0 in Hvx; cbn in Hvx; lia|].
      split; [exact Hh|]. split; [exact Hb | exact Hin].
    - rewrite (proj2 (Z.eqb_neq ex 0) XN) in MS1. cbv iota in MS1.
      pose proof (bm_fr _ _ _ _ HMx) as Hfrx.
      pose proof (bm_sh _ _ _ _ HMx) as (_ & _ & ZSx & _).
      assert (W96x : forall x : word, S + 112 <= bv_unsigned x < S + 116 -> Mx x <> None)
        by (intros x Hx; apply (bm_map_S _ _ _ _ HMx); lia).
      destruct (Z_le_gt_dec ex (ir_bits (w_r (b_w b)))) as [XB|XL].
      + (* enough bits: the add *)
        left. rewrite (proj2 (Z.leb_le ex (ir_bits (w_r (b_w b)))) XB) in MS1. cbv iota in MS1.
        assert (H64h : 0 <= ir_hold (w_r (b_w b)) < 2 ^ 64)
          by (assert (2 ^ ir_bits (w_r (b_w b)) <= 2 ^ 64) by (apply Z.pow_le_mono_r; lia); lia).
        destruct (dx_add Mx R1 FA S ex (ir_hold (w_r (b_w b))) (ir_bits (w_r (b_w b))) (code_val h) RNG
                    ltac:(keepr; exact F9) R1_10 ltac:(keepr; exact V26) ltac:(keepr; exact V18) ltac:(lia) ltac:(lia)
                    ltac:(lia) H64h ltac:(lia) ltac:(lia) DSF AmF Am_S ZSx C336x ltac:(fsl Hfrx) C96x W96x
                    (fp_frame472 v RNG FP C) (fp_S v RNG FP) (fp_shS v RNG FP C))
          as (R2 & MS2 & R2_26 & R2_18 & R2_12 & FR2).
        assert (NB : NEEDBITS ex (dsxw h (b_w b)) = ARun tt (dsxw h (b_w b))) by (apply needbits_k_done; exact XB).
        pose proof (BITSv_bound (ir_hold (w_r (b_w b))) ex ltac:(lia)) as Bi.
        exists (bx_post addO ex (dsxw h (b_w b))), R2,
          (wbytes Mx (zw (S + 112)) (Z_to_le_bytes 4 (code_val h + BITSv (ir_hold (w_r (b_w b))) ex))).
        split; [rewrite (bx_run addO (dsxw h (b_w b)) (dsxw h (b_w b)) ltac:(rewrite Hwx_e; lia)
                           ltac:(rewrite Hwx_e; exact NB)); rewrite Hwx_e; reflexivity|].
        split; [exact (mstepsF_trans s6a_segs RNG _ _ _ MS1 MS2)|].
        split; [apply (ib_mframe_trans v M Mx); [exact MFx|]; apply ib_mframe_w; rewrite ?length_Z_to_le_bytes;
                cbn [Z.of_nat Pos.of_succ_nat Pos.succ]; [lia | lia | intros ? ?; lia]|].
        split; [exact (ibmem_offst (bset_w b (dsxw h (b_w b))) (bx_post addO ex (dsxw h (b_w b))) I0 Mx
                 (code_val h + BITSv (ir_hold (w_r (b_w b))) ex) HMx eq_refl eq_refl eq_refl eq_refl eq_refl)|].
        split; [unfold IBFIX; keepr; exact HF|].
        split.
        { unfold IBVARS3S. cbn [bx_post lsym_drop dsxw wset_r wset_s w_r irset_bits irset_hold
            ir_hold ir_bits ir_have].
          rewrite Z.shiftr_div_pow2 by lia. rewrite wrap32_id by lia.
          split; [exact R2_26|]. split; [exact R2_18|]. keepr. exact V21. }
        split; [keepr; exact G25|].
        split; [cbn [bx_post lsym_drop dsxw wset_r wset_s w_r irset_bits irset_hold ir_left]; keepr; exact G22|].
        split; [exact R2_12|].
        split; [apply cell_write_other; [exact Clx | ..]; rewrite ?length_Z_to_le_bytes; lia|].
        split; [apply cell_write_same; lia|].
        split; [apply cell_write_other; [exact C336x | ..]; rewrite ?length_Z_to_le_bytes; lia|].
        split; [keepr; exact G20|].
        split; [apply cell_write_other; [exact C296x | ..]; rewrite ?length_Z_to_le_bytes; lia|].
        do 8 (split; [reflexivity|]).
        split; [cbn [bx_post lsym_drop addO dsxw wset_r wset_s w_s w_r iset_extra iset_offset is_offset]; lia|].
        cbn [bx_post lsym_drop dsxw wset_r wset_s w_r w_c irset_bits irset_hold ir_hold ir_bits ir_have ir_next].
        rewrite Z.shiftr_div_pow2 by lia. rewrite wrap32_id by lia.
        split; [exact (IbA_LenSym5p.drop_lt _ _ _ Hh (conj (proj1 Hex) XB))|]. split; [lia | exact Hin].
      + (* bits < extra: the loop *)
        rewrite (proj2 (Z.leb_gt ex (ir_bits (w_r (b_w b)))) ltac:(lia)) in MS1. cbv iota in MS1.
        pose proof (dx_loop v C RNG FP 8 (bset_w b (dsxw h (b_w b))) I0 R1 Mx ex (ir_left (w_r (b_w b)))
                      HMx HF1 HV1 R1_25 R1_22 (R1_13 XN) C100x
                      ltac:(lia) ltac:(cbn [b_w bset_w dsxw wset_s w_r]; lia) Hh Hin
                      ltac:(cbn [b_w bset_w dsxw wset_s w_r Z.of_nat Pos.of_succ_nat Pos.succ]; lia)) as L.
        change (b_w (bset_w b (dsxw h (b_w b)))) with (dsxw h (b_w b)) in L.
        destruct (NEEDBITS_k 8 ex (dsxw h (b_w b))) as [[] w1 | w1 | rc w1] eqn:NB; [| | contradiction].
        2:{ (* in() at the loop *)
          right. destruct L as (R2 & M2 & MS2 & MF2 & AO2 & HM2 & HF2 & Hz2 & El2 & Q10 & Q11 & Q1).
          assert (C400' : cell s6a_segs M2 (FA + 392) 8 (ir_left (w_r w1))).
          { rewrite El2. cbn [dsxw wset_s w_r].
            eapply cell_agree_out; [exact AO2 | intros ? ? ?; cbn [in_franges] in *; lia | lia | lia | exact C400x]. }
          assert (C344' : cell s6a_segs M2 (FA + 344) 8 ((S + 116) / 2 ^ 3 + 2147450880)).
          { eapply cell_agree_out; [exact AO2 | intros ? ? ?; cbn [in_franges] in *; lia | lia | lia | exact C176x]. }
          destruct (dx_null_leave b w1 I0 R2 M2 ((S + 116) / 2 ^ 3 + 2147450880) HM2 HF2 Hz2 C400' C344' BX Q10 Q11 Q1
                      Hn Hz)
            as (R3 & M3 & MS3 & MF3 & HM3 & HF3 & HL3 & Q400 & Q22 & Q19).
          exists w1, R3, M3.
          split; [apply bx_leave; [rewrite Hwx_e; lia | rewrite Hwx_e; exact NB]|].
          split; [exact (mstepsF_trans s6a_segs RNG _ _ _ MS1 (mstepsF_trans s6a_segs RNG _ _ _ MS2 MS3))|].
          split; [eapply ib_mframe_trans; [exact MFx | eapply ib_mframe_trans; [exact MF2 | exact MF3]]|].
          split; [exact HM3|]. split; [exact HF3|]. split; [exact HL3|]. split; [exact Q400|].
          split; [exact Q22 | exact Q19]. }
        left.
        destruct L as (R2 & M2 & MS2 & MF2 & AO2 & HM2 & HF2 & HV2 & Q10 & Q25 & Q22 & QS & Es & Ec & Ep & El & Hh2 & Hb2
                       & Hin2).
        pose proof HV2 as (W26 & W18 & W21).
        pose proof (bm_fr _ _ _ _ HM2) as Hfr2. pose proof (bm_sh _ _ _ _ HM2) as (_ & _ & ZS2 & _).
        assert (H64h : 0 <= ir_hold (w_r w1) < 2 ^ 64)
          by (assert (2 ^ ir_bits (w_r w1) <= 2 ^ 64) by (apply Z.pow_le_mono_r; lia); lia).
        assert (AOc : forall a n vv, cell s6a_segs Mx a n vv -> 0 <= a -> a + Z.of_nat n <= 2 ^ 64 ->
                      (a + Z.of_nat n <= NF + 32 \/ NF + 40 <= a) -> cell s6a_segs M2 a n vv).
        { intros a n vv Hc H1 H2 H3. eapply cell_agree_out; [exact AO2 | | lia | lia | exact Hc].
          intros y Hy Hin'. cbn [in_franges] in Hin'. lia. }
        pose proof (bx_d_sS v C) as DsS.
        assert (DNS : NF + 40 <= S \/ S + 7176 <= NF + 32)
          by (assert (P : forall x, S <= x < S + 7176 -> ~ (NF <= x < NF + 64))
                by (intros x Hx; exact (proj2 (proj2 (DsS x Hx))));
              pose proof (ptw_iv S 7176 NF 64 ltac:(lia) ltac:(lia) P); lia).
        assert (DNF : NF + 40 <= FA \/ FA + 472 <= NF + 32) by lia.
        assert (Cl2 : cell s6a_segs M2 (S + 108) 4 (is_length (w_s (b_w b)))) by (apply AOc; [exact Clx | lia | zl | lia]).
        assert (C3362 : cell s6a_segs M2 (FA + 336) 8 ((S + 112) / 2 ^ 3 + 2147450880))
          by (apply AOc; [exact C336x | lia | zl | lia]).
        assert (C962 : cell s6a_segs M2 (S + 112) 4 (code_val h)) by (apply AOc; [exact C96x | lia | zl | lia]).
        assert (C2962 : cell s6a_segs M2 (FA + 296) 8 (W + ir_put (w_r (b_w b))))
          by (apply AOc; [exact C296x | lia | zl | lia]).
        destruct (dx_add M2 R2 FA S ex (ir_hold (w_r w1)) (ir_bits (w_r w1)) (code_val h) RNG
                    ltac:(destruct HF2 as (_ & _ & X & _); exact X) Q10 W26 W18 ltac:(lia) ltac:(lia) ltac:(lia) H64h
                    ltac:(lia) ltac:(lia) DSF AmF Am_S ZS2 C3362 ltac:(fsl Hfr2) C962
                    ltac:(intros x Hx; apply (bm_map_S _ _ _ _ HM2); lia)
                    (fp_frame472 v RNG FP C) (fp_S v RNG FP) (fp_shS v RNG FP C))
          as (R3 & MS3 & R3_26 & R3_18 & R3_12 & FR3).
        pose proof (BITSv_bound (ir_hold (w_r w1)) ex ltac:(lia)) as Bi.
        assert (Ew1s : w_s w1 = w_s (dsxw h (b_w b))) by exact Es.
        exists (bx_post addO ex w1), R3,
          (wbytes M2 (zw (S + 112)) (Z_to_le_bytes 4 (code_val h + BITSv (ir_hold (w_r w1)) ex))).
        split; [rewrite (bx_run addO (dsxw h (b_w b)) w1 ltac:(rewrite Hwx_e; lia)
                           ltac:(rewrite Hwx_e; exact NB)); rewrite Hwx_e; reflexivity|].
        split; [exact (mstepsF_trans s6a_segs RNG _ _ _ MS1 (mstepsF_trans s6a_segs RNG _ _ _ MS2 MS3))|].
        split; [apply (ib_mframe_trans v M Mx); [exact MFx|]; apply (ib_mframe_trans v Mx M2); [exact MF2|];
                apply ib_mframe_w; rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ];
                [lia | lia | intros ? ?; lia]|].
        split.
        { apply (ibmem_offst (bset_w b w1) _ I0 M2 _ HM2); [| reflexivity .. ].
          cbn [bx_post lsym_drop addO wset_r wset_s w_s b_w bset_w]. rewrite Ew1s. cbn [dsxw wset_s w_s iset_extra
            iset_offset is_offset]. reflexivity. }
        split; [unfold IBFIX; keepr; exact HF2|].
        split.
        { unfold IBVARS3S. cbn [bx_post lsym_drop wset_r wset_s w_r irset_bits irset_hold
            ir_hold ir_bits ir_have].
          rewrite Z.shiftr_div_pow2 by lia. rewrite wrap32_id by lia.
          split; [exact R3_26|]. split; [exact R3_18|]. keepr. exact W21. }
        split; [keepr; exact Q25|].
        split; [cbn [bx_post lsym_drop wset_r wset_s w_r irset_bits irset_hold ir_left]; rewrite El;
                cbn [dsxw wset_s w_r]; keepr; exact Q22|].
        split; [exact R3_12|].
        cbn [bx_post lsym_drop addO wset_r wset_s w_s w_c w_r irset_bits irset_hold ir_put ir_left
             iset_offset is_offset is_length is_mode is_wsize is_whave is_window].
        rewrite Ew1s. cbn [dsxw wset_s w_s iset_extra iset_offset is_offset is_length is_mode is_wsize is_whave
                           is_window].
        split; [apply cell_write_other; [exact Cl2 | ..]; rewrite ?length_Z_to_le_bytes; lia|].
        split; [apply cell_write_same; lia|].
        split; [apply cell_write_other; [exact C3362 | ..]; rewrite ?length_Z_to_le_bytes; lia|].
        split; [keepr; rewrite QS; exact R1_20|].
        split; [rewrite Ep; apply cell_write_other; [exact C2962 | ..]; rewrite ?length_Z_to_le_bytes; lia|].
        split; [exact Ec|]. split; [exact Ep|]. split; [exact El|].
        do 5 (split; [reflexivity|]).
        split; [lia|].
        cbn [ir_hold ir_bits ir_have ir_next irset_bits irset_hold].
        rewrite Z.shiftr_div_pow2 by lia. rewrite wrap32_id by lia.
        split; [exact (IbA_LenSym5p.drop_lt _ _ _ Hh2 (conj (proj1 Hex) (proj1 Hb2)))|]. split; [lia | exact Hin2].
  Qed.
End Dx.
End FXG.
