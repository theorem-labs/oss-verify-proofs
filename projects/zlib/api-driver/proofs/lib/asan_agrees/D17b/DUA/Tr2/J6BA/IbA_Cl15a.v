(* ZIB_A, arm group TABLE (       ,           ): the ASan twin of                 CODELENS's repeat code 16 over the
   relation, on IbA_Cl4a's walks: NEEDBITS(here.bits + 2) with at most one byte (or in() refusing, to inf_leave); then
   have = 0 is "invalid bit length repeat" (IbA_Cl6c.r16_zero, to the dispatch), else len = lens[have - 1], copy =
   3 + BITS(2) (IbA_Cl6b.r16_fin) and the shared end (IbA_Cl12a.cl_tail_rel).
   zlib 1.4 (                       ): the same port as IbA_Cl13a's; r16_zero's BAD end now also stores left back to
   frame 392 (IbMem6a.ibmem_f400) and restores s6 = ZP, and its IBVARS has a2 = W + put (frame 296). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbFp6a IbA_TabFp.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState Inftrees InftreesCoverage InflateFast InflateArms InfBack InflateGarbBase InflateInv InflateInvTab InflateInvDec InfBackClinv.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require DAImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Segs6a ShadowE1 ShadowSym.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.J6S Require Import InflMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require ZArmsGen.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require IbA_Sto6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbCtx6a IbLib6a IbMem6a IbPull6a IbIn6a IbA_Tab0a IbA_Tab1a IbA_Tab3a IbA_Tab6a IbA_Tab8a IbA_Tab9a IbA_Tab11a IbA_Tab12a IbA_Tab13a IbA_Tab16a IbA_Cl1a IbA_Cl1b IbA_Cl2a IbA_Cl4a IbA_Cl6a IbA_Cl6b IbA_Cl6c IbA_Cl6d IbA_ClMa IbA_Cl9a IbA_Cl10a IbA_Cl11a IbA_Cl12a IbA_Cl13a.
Import ListNotations.
Local Open Scope Z_scope.
#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
(*           A08 speed (    (1) text-local lia; every Section lemma has Proof using, About SAME as the base edition):
   lia first over the goal-relevant facts only (LiaTuning's UNGUARDED prune, rv4_ids false), the whole-context lia
   after it. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import LiaTuning.
Local Ltac prune_rel_ug := ltac2:(Ltac2.Control.enter (fun _ => Ltac2.Std.clear
  (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.LiaTuning.rv4_ids Ltac2.Init.false (Ltac2.Control.hyps ())))).
Local Ltac rlia := prune_rel_ug; zify_noeuclid_nosat; Z.euclidean_division_equations_cleanup; xlia zchecker.
Local Ltac lia ::= first [ rlia | (Zify.zify; xlia zchecker) ].
(* A08 speed kit step 6 (            ): lia over Z arithmetic only, the full lia as fallback. is_arithD / keep_arithD =
              's is_arithZ / keep_arith (                     ) plus the \/ case. *)
Local Ltac is_arithD T :=
  lazymatch T with
  | ?A /\ ?B => is_arithD A; is_arithD B
  | ?A \/ ?B => is_arithD A; is_arithD B
  | @eq Z _ _ => idtac
  | ~ (@eq Z _ _) => idtac
  | Z.le _ _ => idtac
  | Z.lt _ _ => idtac
  | Z.ge _ _ => idtac
  | Z.gt _ _ => idtac
  end.
Local Ltac keep_arithD :=
  repeat match goal with
         | H : ?T |- _ =>
             lazymatch type of T with Prop => idtac end;
             tryif is_arithD T then fail else clear H
         end.
Local Ltac lia_k := first [ (keep_arithD; lia) | lia ].

(** once NEEDBITS ran, code 16 never asks for input *)
Lemma cl_need16_nleave : forall here w w2 wl, code_val here = 16 -> NEEDBITS (code_bits here + 2) w = ARun tt w2 ->
  abind (cl_need here) cl_end w <> ALeave wl.
Proof.
  intros here w w2 wl Hv NB E. unfold abind at 1 in E.
  destruct (Z.eq_dec (is_have (w_s w2)) 0) as [H0|H1].
  - rewrite (need16_bad here w w2 Hv NB H0) in E. cbv beta iota in E. exact (cl_end_nleave _ _ _ E).
  - rewrite (need16 here w w2 Hv NB H1) in E. cbv beta iota in E. exact (cl_end_nleave _ _ _ E).
Qed.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.
(* A08 speed kit step 6: D6A/ShadowSym.v's sh_rd / sh_sep word for word, `lia` -> `lia_k` (text-local). *)
Local Ltac sh_rd ::=
  lazymatch goal with
  | |- exists bs, rdn ?segs ?m (zw (?x / 2 ^ 3 + 2147450880)) 1 = Some bs /\ bytes_le_to_Z bs = 0 =>
      first [ match goal with
              | H : shz0 segs m ?P ?len |- _ => apply (sh0_rd segs m P len x H); lia_k
              end
            | match goal with
              | H : StackA.stk_shz0 segs m ?sp ?STK |- _ => apply (stk0_rd segs m sp STK x H); lia_k
              end ]
  end.
Local Ltac sh_sep ::=
  lazymatch goal with
  | |- ?x / 2 ^ 3 + 2147450881 <= ?b \/ ?c <= ?x / 2 ^ 3 + 2147450880 =>
      first [ match goal with
              | Ha : LayoutA.amem_rng ?a ?n |- _ => apply (sh_apart_sub a n a n x b c Ha Ha); lia_k
              end
            | match goal with
              | Ha : LayoutA.amem_rng ?a ?n, Hb : LayoutA.amem_rng ?b' ?m' |- _ => apply (sh_apart_sub a n b' m' x b c Ha Hb); lia_k
              end ]
  | |- ?c <= ?x / 2 ^ 3 + 2147450880 \/ ?x / 2 ^ 3 + 2147450881 <= ?b =>
      first [ match goal with
              | Ha : LayoutA.amem_rng ?a ?n |- _ => apply (sh_apart_sub' a n a n x b c Ha Ha); lia_k
              end
            | match goal with
              | Ha : LayoutA.amem_rng ?a ?n, Hb : LayoutA.amem_rng ?b' ?m' |- _ => apply (sh_apart_sub' a n b' m' x b c Ha Hb); lia_k
              end ]
  end.

Section ClR16.
  Variable v : ibcv.
  Hypothesis C : ibctx v.
  Variable RNG : footprint.
  Hypothesis FP : IBFP v RNG.
  Variable HP : (word -> option byte) -> Prop.
  Hypothesis HP_mf : forall M M', HP M -> ib_mframe v M M' -> HP M'.
  Local Abbreviation FA := (fa_of (bc_sp v)).
  Local Abbreviation S := (bc_S v).
  Local Abbreviation CP := (bc_CP v).
  Local Abbreviation NF := (bc_NF v).
  Local Abbreviation ZP := (bc_ZP v).

  (** (16) from NEEDBITS's end (r16_D; model state at bx, NEEDBITS run from w0) to the end of the trip *)
  Lemma cl_r16_after : forall (bx : ibst) (I0 : Z) (R : bvmap 5 word) (M : word -> option byte) (here : Z) (w0 : iw),
    code_val here = 16 -> NEEDBITS (code_bits here + 2) w0 = ARun tt (b_w bx) ->
    IBMEM v bx I0 M -> HP M -> rpk v bx R M here ->
    1 <= code_bits here <= 7 -> code_bits here + 2 <= ir_bits (w_r (b_w bx)) < 64 ->
    257 <= is_nlen (w_s (b_w bx)) <= 286 -> 1 <= is_ndist (w_s (b_w bx)) <= 30 ->
    0 <= is_have (w_s (b_w bx)) < is_nlen (w_s (b_w bx)) + is_ndist (w_s (b_w bx)) ->
    rep_post v RNG HP bx I0 R M r16_D (abind (cl_need here) cl_end w0).
  Proof using fx v C RNG FP HP HP_mf.
    fp_ctx v C RNG FP.
    intros bx I0 R M here w0 Hv NB HM HPM (HF & HV & TK & T2 & TC & G19 & G26 & C104 & C120 & C144) Hcb Hb Hnl Hnd Hhv.
    clA_ctx v C HM.
    pose proof (bm_arrs _ _ _ _ HM) as (L1 & L2 & L3 & Cl & Cw & Cc & B1 & B2 & B3 & _).
    assert (C384 : cell s6a_segs M (FA + 384) 8 (S + 156)) by tb_fs.
    assert (C80 : cell s6a_segs M (FA + 80) 8 (S + 1384)) by tb_fs.
    assert (C401 : cell s6a_segs M (FA + 400) 8 AddrA.f_ib_in) by tb_fs.
    assert (W392 : forall x : word, FA + 392 <= bv_unsigned x < FA + 400 -> M x <> None)
      by (intros y Hy; apply (bm_map_f _ _ _ _ HM); lia).
    assert (C440 : cell s6a_segs M (FA + 440) 8 (S + 168)) by tb_fs.
    assert (C184 : cell s6a_segs M (FA + 192) 8 (shadow_of (ZP + 48))) by tb_fs.
    assert (C192 : cell s6a_segs M (FA + 200) 8 (ZP + 48)) by tb_fs.
    assert (C368 : cell s6a_segs M (FA + 360) 8 (shadow_of (S + 8))) by tb_fs.
    assert (C376 : cell s6a_segs M (FA + 368) 8 (S + 8)) by tb_fs.
    assert (Cbad : cell s6a_segs M (FA + 272) 8 BAD) by tb_fs.
    assert (ShZ : cell s6a_segs M (shadow_of (ZP + 48)) 1 0)
      by (apply (shz0_cell s6a_segs M ZP 112); [lia | lia | lia | exact ZZ | lia]).
    assert (Sh8 : cell s6a_segs M (shadow_of (S + 8)) 1 0)
      by (apply (shz0_cell s6a_segs M S 7176); [lia | lia | lia | exact ZS | lia]).
    assert (WZ : forall x : word, ZP + 48 <= bv_unsigned x < ZP + 56 -> M x <> None)
      by (intros y Hy; apply (bm_map_Z _ _ _ _ HM); lia).
    assert (W8 : forall x : word, S + 8 <= bv_unsigned x < S + 12 -> M x <> None)
      by (intros y Hy; apply (bm_map_S _ _ _ _ HM); lia).
    pose proof HF as (F2 & F8 & F9 & F23 & F24 & F3 & F4). pose proof HV as (V26 & V18 & V21).
    pose proof TK as (T22 & CL & TF & Hlf & CPt & Hb' & Hh & Hin).
    assert (C32 : cell s6a_segs M (FA + 32) 8 ((S + 148) / 2 ^ 3 + 2147450880)) by (destruct TF as (T32 & _); exact T32).
    pose proof TC as (A128 & A132 & A136 & A140).
    assert (HFA : 0 < FA < 2 ^ 59) by lia. assert (HS : 0 < S < 2 ^ 47) by lia.
    assert (HZ : 0 < ZP < 2 ^ 47) by lia. assert (HFN : 472 <= bc_sp v - FA) by lia.
    assert (DZF' : ZP + 112 <= FA \/ FA + (bc_sp v - FA) <= ZP) by exact DZF.
    set (w2 := b_w bx) in *.
    assert (H64 : 0 <= ir_hold (w_r w2) < 2 ^ 64).
    { split; [lia|]. eapply Z.lt_le_trans; [apply Hh|]. apply Z.pow_le_mono_r; lia. }
    unfold rep_post.
    destruct (Z.eq_dec (is_have (w_s w2)) 0) as [H0|H1].
    - (* have = 0: invalid bit length repeat *)
      assert (E : abind (cl_need here) cl_end w0 = ARun false (badw (dropw (code_bits here) w2))).
      { unfold abind at 1. rewrite (need16_bad here w0 w2 Hv NB H0). reflexivity. }
      rewrite E.
      rewrite H0 in A140.
      pose proof (r16_zero M R FA S ZP (bc_sp v - FA) (ir_left (w_r w2)) (bc_W v + ir_put (w_r w2))) as W. clA_feed W.
      specialize (W (ir_hold (w_r w2)) (ir_bits (w_r w2)) (code_bits here)). clA_feed W.
      destruct W as (R1 & MS1 & R1_19 & R1_12 & R1_26 & R1_22 & R1_27 & R1_18 & R1_20 & FR1).
      assert (Ed : ir_hold (w_r (dropw (code_bits here) w2)) = ir_hold (w_r w2) / 2 ^ code_bits here)
        by (unfold dropw; cbn [w_r wset_r ir_hold irset_bits irset_hold]; apply Z.shiftr_div_pow2; lia).
      assert (Ebd : ir_bits (w_r (dropw (code_bits here) w2)) = ir_bits (w_r w2) - code_bits here)
        by (unfold dropw; cbn [w_r wset_r ir_bits irset_bits irset_hold]; apply wrap32_id; lia).
      destruct (ibmem_bad v C bx I0 M (badw (dropw (code_bits here) w2)) tab_msg_rep HM ltac:(unfold tab_msg_rep; lia)
                  eq_refl eq_refl eq_refl eq_refl eq_refl) as (HM1 & MF1).
      exists R1. eexists. split; [exact MS1|].
      split; [apply (ib_mframe_trans v _ _ _ MF1); clA_mfr 0|].
      split; [exact (ibmem_f400 v _ _ _ _ C HM1)|].
      split; [refine (HP_mf M _ HPM _); apply (ib_mframe_trans v _ _ _ MF1); clA_mfr 0|].
      split.
      { unfold IBHEAD. split; [unfold IBFIX; rewrite R1_22; clA_keepr; repeat split; assumption|].
        split; [exact R1_26 | exact R1_19]. }
      split.
      { unfold IBVARS. cbv zeta. cbn [badw w_r wset_s wset_c]. rewrite Ed, Ebd.
        split; [exact R1_27|]. split; [exact R1_18|]. split; [clA_keepr; exact V21 | exact R1_12]. }
      change (ir_left (w_r (badw (dropw (code_bits here) w2)))) with (ir_left (w_r w2)).
      apply cell_write_same; lia.
    - (* have > 0: len = lens[have - 1] *)
      assert (E : abind (cl_need here) cl_end w0
                  = cl_end (Some (arr_get (is_lens (w_s w2)) (is_have (w_s w2) - 1), 3 + rep_b here 2 w2))
                           (rep_w here 2 w2)).
      { unfold abind at 1. rewrite (need16 here w0 w2 Hv NB H1). reflexivity. }
      rewrite E.
      set (h := is_have (w_s w2)) in *.
      set (prev := arr_get (is_lens (w_s w2)) (h - 1)) in *.
      pose proof (Cl (h - 1) ltac:(lia)) as Cpv. cbv beta in Cpv. fold prev in Cpv.
      pose proof (B1 (h - 1) ltac:(lia)) as Hpv. fold prev in Hpv.
      assert (Cpv' : cell s6a_segs M (S + 168 + (h - 1) * 2 ^ 1) 2 prev)
        by (replace (S + 168 + (h - 1) * 2 ^ 1) with (S + 168 + 2 * (h - 1)) by lia; exact Cpv).
      pose proof (r16_fin M R FA S (ir_hold (w_r w2)) (ir_bits (w_r w2)) (code_bits here) h) as W. clA_feed W.
      specialize (W prev). clA_feed W.
      destruct W as (R1 & MS1 & R1_11 & R1_12 & R1_26 & R1_18 & R1_19 & R1_20 & FR1).
      rewrite <- (rep_b_eq here 2 w2) in R1_12 by lia.
      rewrite <- (rep_w_hold here 2 w2) in R1_26 by lia.
      rewrite <- (rep_w_bits here 2 w2) in R1_18 by lia.
      assert (Rb2 : 0 <= rep_b here 2 w2 < 4)
        by (rewrite rep_b_eq by lia; change 4 with (2 ^ 2); apply Z.mod_pos_bound; lia).
      assert (HM3 : IBMEM v (bset_w bx (rep_w here 2 w2)) I0 M).
      { apply (ibmem_ws v C bx _ I0 M HM); [| reflexivity | reflexivity | reflexivity | reflexivity].
        exact (ibmem_sf v _ _ _ HM). }
      assert (HF1 : IBFIXL v R1) by (unfold IBFIXL; clA_keepr; repeat split; assumption).
      assert (HV3 : IBVARS3 (rep_w here 2 w2) R1).
      { unfold IBVARS3. split; [exact R1_26|]. split; [exact R1_18|]. clA_keepr. exact V21. }
      assert (TK3 : tkeep v (rep_w here 2 w2) R1 M).
      { unfold tkeep. cbv zeta. rewrite (rep_w_bits here 2 w2), (rep_w_hold here 2 w2) by lia.
        split; [clA_keepr; exact T22|]. split; [exact CL|]. split; [exact TF|].
        split; [exact Hlf|]. split; [exact CPt|]. split; [lia|].
        split.
        { split; [apply Z.div_pos; [apply Z.div_pos; [lia | apply Z.pow_pos_nonneg; lia] | apply Z.pow_pos_nonneg; lia]|].
          apply shiftr_lt_pow2; [| lia].
          split; [apply Z.div_pos; [lia | apply Z.pow_pos_nonneg; lia] | apply shiftr_lt_pow2; lia]. }
        exact Hin. }
      pose proof (cl_tail_rel v C RNG FP HP HP_mf (bset_w bx (rep_w here 2 w2)) I0 R1 M prev (3 + rep_b here 2 w2) HM3 HPM HF1
                    HV3 TK3 T2 TC R1_20 ltac:(clA_keepr; exact G26) R1_19 R1_11 ltac:(rewrite R1_12; f_equal; lia)
                    C104 C120 C144 Hpv ltac:(lia)
                    Hnl Hnd Hhv) as P.
      cbv zeta in P. rewrite b_w_bset in P.
      revert P. destruct (cl_end (Some (prev, 3 + rep_b here 2 w2)) (rep_w here 2 w2)) as [[|] w' | wl | rc w'];
        intros P; [| | destruct P | destruct P].
      + destruct P as (R2 & M2 & MS2 & MF2 & HM2 & HP2 & HK2 & TC2 & Er & Ec & Em & El & En & Enl & End & Eh).
        exists R2, M2. split; [exact (mstepsF_trans s6a_segs RNG _ _ _ MS1 MS2)|].
        split; [exact MF2|]. split; [exact HM2|]. split; [exact HP2|]. split; [exact HK2|]. split; [exact TC2|].
        split; [exact Ec|]. split; [exact Em|]. split; [exact El|]. split; [exact En|]. split; [exact Enl | exact End].
      + destruct P as (R2 & M2 & MS2 & Rest). exists R2, M2.
        split; [exact (mstepsF_trans s6a_segs RNG _ _ _ MS1 MS2) | exact Rest].
  Qed.

  (** repeat code 16 from here: NEEDBITS (at most one byte, or in() refusing), then the end *)
  Lemma cl_r16_rel : forall (bx : ibst) (I0 : Z) (R : bvmap 5 word) (M : word -> option byte) (here : Z),
    clc v HP bx I0 R M here -> code_val here = 16 ->
    rep_post v RNG HP bx I0 R M cl_C (abind (cl_need here) cl_end (b_w bx)).
  Proof using fx v C RNG FP HP HP_mf.
    fp_ctx v C RNG FP.
    intros bx I0 R M here HC Hv.
    destruct HC as (HM & HPM & HF & HV & TK & T2 & TC & G20 & G26 & C104 & C120 & C144 & Hnx & HI & Hm & Hn & Hz & Hlt
                    & (i & G11 & Hi & Ehere) & G19 & Hhe & Hcb & Hcbb).
    clA_ctx v C HM.
    pose proof (bm_arrs _ _ _ _ HM) as (L1 & L2 & L3 & Cl & Cw & Cc & B1 & B2 & B3 & _).
    assert (C392 : cell s6a_segs M (FA + 432) 8 CP) by tb_fs.
    assert (C432 : cell s6a_segs M (FA + 400) 8 AddrA.f_ib_in) by tb_fs.
    pose proof HF as (F2 & F8 & F9 & F23 & F24 & F3 & F4 & F22). pose proof HV as (V26 & V18 & V21).
    pose proof TK as (T22 & CL & TF & Hlf & CPt & Hb & Hh & Hin).
    pose proof HI as (Hnl & Hnd & Hhv & _).
    assert (HFA : 0 < FA < 2 ^ 59) by lia. assert (HS : 0 < S < 2 ^ 47) by lia.
    assert (HMw : IBMEM v (bset_w bx (b_w bx)) I0 M) by (rewrite bset_w_self; exact HM).
    assert (HK : rpk v bx R M here).
    { unfold rpk. split; [exact (IBFIX_L v R HF)|]. split; [exact HV|]. split; [exact TK|]. split; [exact T2|].
      split; [exact TC|]. split; [exact G19|]. split; [exact G26|]. split; [exact C104|]. split; [exact C120 | exact C144]. }
    set (w := b_w bx) in *.
    subst here. set (here := arr_get (is_codes (w_s w)) i) in *.
    destruct (Z_le_gt_dec (code_bits here + 2) (ir_bits (w_r w))) as [Hgo|Hlow].
    - (* enough bits *)
      pose proof (r16_skip M R S (code_bits here) (ir_bits (w_r w)) i (arr_get (is_codes (w_s w)))) as W. clA_feed W.
      destruct W as (R1 & MS1 & R1_20 & FR1).
      assert (HK1 : rpk v bx R1 M here).
      { destruct HK as (K1 & K2 & K3 & K4 & K5 & K6 & K6' & K7). unfold rpk. fold w.
        split; [unfold IBFIXL; clA_keepr; exact K1|]. split; [unfold IBVARS3; clA_keepr; exact K2|].
        split; [unfold tkeep; cbv zeta; clA_keepr; exact K3|]. split; [exact K4|]. split; [exact K5|].
        split; [clA_keepr; exact K6|]. split; [clA_keepr; exact K6' | exact K7]. }
      pose proof (cl_r16_after bx I0 R1 M here w Hv (needbits_k_done 8 _ w Hgo) HM HPM HK1 Hcb ltac:(fold w; lia)
                    Hnl Hnd ltac:(fold w; lia)) as P.
      unfold rep_post in P |- *.
      destruct (abind (cl_need here) cl_end w) as [[|] w' | wl | rc w']; [| | | destruct P].
      + destruct P as (R2 & M2 & MS2 & Rest). exists R2, M2.
        split; [exact (mstepsF_trans s6a_segs RNG _ _ _ MS1 MS2) | exact Rest].
      + destruct P as (R2 & M2 & MS2 & Rest). exists R2, M2.
        split; [exact (mstepsF_trans s6a_segs RNG _ _ _ MS1 MS2) | exact Rest].
      + destruct P as (R2 & M2 & MS2 & Rest). exists R2, M2.
        split; [exact (mstepsF_trans s6a_segs RNG _ _ _ MS1 MS2) | exact Rest].
    - pose proof (r16_loop M R S (code_bits here) (ir_bits (w_r w)) i (arr_get (is_codes (w_s w)))) as W. clA_feed W.
      destruct W as (R1 & MS1 & R1_20 & R1_25 & FR1).
      destruct (Z.eq_dec (ir_have (w_r w)) 0) as [H0|H1].
      + (* nothing unread: in() refuses *)
        assert (NB : NEEDBITS (code_bits here + 2) w = ALeave w) by (apply nb_leave; lia).
        assert (CN : cl_need here w = ALeave w).
        { apply need_leave; [lia|]. rewrite Hv. exact NB. }
        unfold abind at 1. rewrite CN. unfold rep_post.
        rewrite H0 in V21.
        pose proof (r16_call RNG M R1 FA NF CP) as W2. clA_feed W2.
        destruct W2 as (R2 & MS2 & R2_10 & R2_11 & R2_1 & FR2).
        assert (RET : ret_ok (zw r16_R)) by (unfold r16_R, ret_ok, v_jalr, jalr_tgtZ; apply bv_eq; vm_compute; reflexivity).
        destruct (ib_in_null_atS3 v C RNG FP r16_R bx w I0 R2 M RET
                    ltac:(intros M0 R0 H; destruct (r16_ret_fail RNG M0 R0 H) as (R0' & MS0 & _ & F0);
                          exists R0'; split; [exact MS0 | exact F0])
                    HMw ltac:(unfold IBFIXL; clA_keepr; repeat split; assumption) ltac:(clA_keepr; exact G26)
                    H0 CL R2_10 R2_11 R2_1 Hn Hz)
          as (R' & M' & MS' & POST).
        exists R', M'. split; [exact (mstepsF_trans s6a_segs RNG _ _ _ MS1 (mstepsF_trans s6a_segs RNG _ _ _ MS2 MS'))|].
        exact POST.
      + (* one byte off next *)
        destruct (tab_in_rng v C RNG FP bx I0 M HM H1) as (P & L & FpP & FpPs & HP0 & HL & HPL & Hx & Hxe & HL31 & AmP & DPN & Zp).
        pose proof (bm_inrng _ _ _ _ HM) as (Hv0 & _).
        pose proof (bm_in _ _ _ _ HM) as Min. pose proof (bm_next _ _ _ _ HM) as Cnx.
        fold w in Hx, Hxe, Hv0, Min, Cnx.
        assert (Hh31 : ir_have (w_r w) < 2 ^ 31) by lia.
        pose proof (Min 0 ltac:(lia)) as Cby. cbv beta in Cby. rewrite Z.mul_0_r, !Z.add_0_r in Cby.
        pose proof (Hin 0 ltac:(lia)) as Hby. rewrite Z.add_0_r in Hby.
        set (x := I0 + ir_next (w_r w)) in *.
        set (byte := arr_get (ic_input (w_c w)) (ir_next (w_r w))) in *.
        assert (WN : forall y : word, NF + 32 <= bv_unsigned y < NF + 40 -> M y <> None)
          by (intros y Hy; apply (bm_map_N _ _ _ _ HM); unfold IB_NFR; lia).
        destruct (pull1_vals w ltac:(lia) Hh Hby ltac:(lia)) as (Ph & Pb & Pv & Ph2).
        pose proof (nb_pull 7 (code_bits here + 2) w ltac:(lia) H1 ltac:(rewrite Pb; lia)) as NB.
        pose proof (r16_done M R1 NF x byte P L (code_bits here + 2)) as W2. clA_feed W2.
        specialize (W2 (ir_hold (w_r w)) (ir_bits (w_r w)) (ir_have (w_r w))). clA_feed W2.
        destruct W2 as (R2 & MS2 & R2_26 & R2_18 & R2_25 & R2_21 & FR2).
        replace (byte * 2 ^ ir_bits (w_r w) + ir_hold (w_r w)) with (ir_hold (w_r w) + byte * 2 ^ ir_bits (w_r w))
          in R2_26 by lia.
        pose proof (ibmem_pull1 v C bx I0 M HM ltac:(fold w; lia)) as HM1. fold w x in HM1.
        set (M1 := wbytes M (zw (NF + 32)) (Z_to_le_bytes 8 (x + 1))) in *.
        assert (MF1 : ib_mframe v M M1) by (subst M1; clA_mfr 1).
        assert (Wo : forall a n y, 0 <= a -> a + Z.of_nat n <= 2 ^ 64 -> (a + Z.of_nat n <= NF + 32 \/ NF + 40 <= a) ->
                       cell s6a_segs M a n y -> cell s6a_segs M1 a n y).
        { intros a n y Ha0 Ha1 Ha Cy. subst M1. apply cell_write_other; [exact Cy | ..]; rewrite ?length_Z_to_le_bytes; lia. }
        assert (HK2 : rpk v (bset_w bx (pull1 w)) R2 M1 here).
        { destruct HK as (K1 & K2 & K3 & K4 & K5 & K6 & K6' & K7 & K8 & K9). unfold rpk. rewrite b_w_bset.
          change (w_s (pull1 w)) with (w_s w).
          split; [unfold IBFIXL; clA_keepr; exact K1|].
          split; [unfold IBVARS3; rewrite Ph, Pb, Pv; split; [exact R2_26|]; split; [exact R2_18 | exact R2_21]|].
          split.
          { unfold tkeep. cbv zeta. change (ir_left (w_r (pull1 w))) with (ir_left (w_r w)).
            change (ir_put (w_r (pull1 w))) with (ir_put (w_r w)).
            split; [clA_keepr; exact T22|].
            split; [apply Wo; [lia | cbn; lia | cbn; lia | exact CL]|].
            split; [subst M1; apply tfr_w; [exact C | exact TF | tb_len ..]|]. split; [exact Hlf|].
            split; [apply Wo; [lia | cbn; lia | cbn; lia | exact CPt]|].
            split; [rewrite Pb; lia|]. split; [exact Ph2|].
            intros j Hj. rewrite Pv in Hj. unfold pull1. cbn [w_c w_r wset_r ir_next].
            replace (ir_next (w_r w) + 1 + j) with (ir_next (w_r w) + (1 + j)) by lia. apply Hin. lia. }
          split.
          { destruct K4 as (A8 & A344 & A336). unfold tfr2.
            split; [apply Wo; [lia | cbn; lia | cbn; lia | exact A8]|].
            split; [apply Wo; [lia | cbn; lia | cbn; lia | exact A344] | apply Wo; [lia | cbn; lia | cbn; lia | exact A336]]. }
          split.
          { destruct K5 as (A128 & A132 & A136 & A140). unfold tcells.
            split; [apply Wo; [lia | cbn; lia | cbn; lia | exact A128]|].
            split; [apply Wo; [lia | cbn; lia | cbn; lia | exact A132]|].
            split; [apply Wo; [lia | cbn; lia | cbn; lia | exact A136] | apply Wo; [lia | cbn; lia | cbn; lia | exact A140]]. }
          split; [clA_keepr; exact K6|]. split; [clA_keepr; exact K6'|].
          split; [apply Wo; [lia | cbn; lia | cbn; lia | exact K7]|].
          split; [apply Wo; [lia | cbn; lia | cbn; lia | exact K8] | apply Wo; [lia | cbn; lia | cbn; lia | exact K9]]. }
        pose proof (cl_r16_after (bset_w bx (pull1 w)) I0 R2 M1 here w Hv ltac:(rewrite b_w_bset; exact NB) HM1
                      (HP_mf M M1 HPM MF1) HK2 Hcb
                      ltac:(rewrite b_w_bset, Pb; lia) ltac:(rewrite b_w_bset; exact Hnl) ltac:(rewrite b_w_bset; exact Hnd)
                      ltac:(rewrite b_w_bset; change (w_s (pull1 w)) with (w_s w); fold w in Hhv, Hlt; lia)) as PP.
        unfold rep_post in PP |- *.
        destruct (abind (cl_need here) cl_end w) as [[|] w' | wl | rc w'] eqn:Eab;
          [| | exfalso; exact (cl_need16_nleave here w (pull1 w) wl Hv NB Eab) | destruct PP].
        * destruct PP as (R3 & M3 & MS3 & MF3 & HM3 & HP3 & HK3 & TC3 & Ec & Em & El & En & Enl & End).
          exists R3, M3. split; [exact (mstepsF_trans s6a_segs RNG _ _ _ MS1 (mstepsF_trans s6a_segs RNG _ _ _ MS2 MS3))|].
          split; [exact (ib_mframe_trans v _ _ _ MF1 MF3)|].
          rewrite bset_w_twice in HM3. split; [exact HM3|]. split; [exact HP3|]. split; [exact HK3|].
          split; [exact TC3|]. split; [exact Ec|]. split; [exact Em|]. split; [exact El|]. split; [exact En|].
          split; [exact Enl | exact End].
        * destruct PP as (R3 & M3 & MS3 & MF3 & HM3 & HP3 & HH3 & HV3).
          exists R3, M3. split; [exact (mstepsF_trans s6a_segs RNG _ _ _ MS1 (mstepsF_trans s6a_segs RNG _ _ _ MS2 MS3))|].
          split; [exact (ib_mframe_trans v _ _ _ MF1 MF3)|].
          rewrite bset_w_twice in HM3. split; [exact HM3|]. split; [exact HP3|]. split; [exact HH3 | exact HV3].
  Qed.
End ClR16.
End FXG.
