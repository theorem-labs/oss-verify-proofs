(* ZIB_A, arm group TABLE (       ,           ): the ASan twin of                 TABLE's NEEDBITS(14) over the walk's
   relation, on IbA_Tab1a's walks: from the loop's head (+0x44c, a0 = bits, s9 = in_desc) it runs to the counts (ARun)
   or reaches in() with no input left (ALeave, after taking every unread byte). The input byte lies in next_in's buffer
   (NIN) or the one in() last served (INP), each with shz shadow (IbA_Type5a's RNG).
   zlib 1.4 (                       ): the head is + 0x428 with s3 = bits, s8 = 6 the loop bound, s10 = the in()
   pointer and in_desc in frame 432 (IbA_Tab1a); the locals over IBVARS3 (put is in the frame while TABLE runs). *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState InflateArms InfBack.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require DAImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Segs6a ShadowE1 ShadowSym.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.J6S Require Import InflMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require ZArmsGen.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbCtx6a IbLib6a IbMem6a IbPull6a IbIn6a IbA_Tab1a.
Import ListNotations.
Local Open Scope Z_scope.
#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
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

(** zlib 1.4 (                       ): IbCtx6a's IBVARS without put. The TABLE arm spills put (a2) to FA + 296
    (IbA_Tab1a.tab_spill; IBMEM's bm_put) and its NEEDBITS loop's shadow slow path writes a2 (+ 0x484), so inside
    TABLE's loops the C locals in registers are hold (s11), bits (s2) and have (s5) only. *)
Definition IBVARS3 (w : iw) (R : bvmap 5 word) : Prop :=
  getr R 27 = zw (ir_hold (w_r w)) /\ getr R 18 = zw (ir_bits (w_r w)) /\ getr R 21 = zw (ir_have (w_r w)).

(* g-residue's IbA_Type4a tactics: a frame slot; the frame of a store chain (reflexivity before lia) *)
Ltac tb_fs := eapply ib_fslot; [eassumption | unfold ib_fslots; cbn [In]; repeat (first [left; reflexivity | right])].
Ltac tb_zl := cbn [Z.of_nat Pos.of_succ_nat Pos.succ]; lia.
Ltac tb_mf :=
  split; [intros ? ?; repeat apply wbytes_grows; assumption|];
  intros ? ? ? ? ? ? ? ? ?; rewrite !wbytes_inside; rewrite ?length_Z_to_le_bytes; first [reflexivity | tb_zl].

(* agree outside next's slot across one store there *)
Ltac tb_agn := apply agree_out_wbytes; [apply agree_out_refl | lia | rewrite ?length_Z_to_le_bytes; tb_zl
                                      | intros ? ?; rewrite ?length_Z_to_le_bytes in *; cbn [in_franges]; tb_zl].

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

Section Need.
  Variable v : ibcv.
  Hypothesis C : ibctx v.
  Variable RNG : footprint.
  Hypothesis FP : IBFP v RNG.
  Local Abbreviation FA := (fa_of (bc_sp v)).
  Local Abbreviation S := (bc_S v).
  Local Abbreviation NF := (bc_NF v).
  Local Abbreviation CP := (bc_CP v).

  Lemma tab_need : forall (k : nat) (b : ibst) (I0 : Z) (R : bvmap 5 word) (M : word -> option byte),
    IBMEM v b I0 M -> IBFIX v R -> IBVARS3 (b_w b) R -> getr R 10 = zw (ir_bits (w_r (b_w b))) ->
    getr R 26 = zw AddrA.f_ib_in -> getr R 24 = zw 6 ->
    0 <= ir_bits (w_r (b_w b)) <= 13 -> 0 <= ir_hold (w_r (b_w b)) < 2 ^ ir_bits (w_r (b_w b)) ->
    (forall j, 0 <= j < ir_have (w_r (b_w b)) ->
               0 <= arr_get (ic_input (w_c (b_w b))) (ir_next (w_r (b_w b)) + j) < 256) ->
    14 <= ir_bits (w_r (b_w b)) + 8 * Z.of_nat k ->
    match NEEDBITS_k k 14 (b_w b) with
    | ARun _ w1 => exists R1 M1, mstepsF s6a_segs RNG (mkst R (zw tab_H) M s6a_rom) (mkst R1 (zw tab_E) M1 s6a_rom)
        /\ ib_mframe v M M1 /\ agree_out [(NF + 32, 8)] M M1 /\ IBMEM v (bset_w b w1) I0 M1 /\ IBFIX v R1 /\ IBVARS3 w1 R1
        /\ (forall q, reg_in q [10; 11; 12; 18; 19; 21; 27]%bv = false -> getr R1 q = getr R q)
        /\ 0 <= ir_hold (w_r w1) < 2 ^ ir_bits (w_r w1) /\ 14 <= ir_bits (w_r w1) <= 21
        /\ (forall j, 0 <= j < ir_have (w_r w1) -> 0 <= arr_get (ic_input (w_c w1)) (ir_next (w_r w1) + j) < 256)
        /\ w_s w1 = w_s (b_w b) /\ ir_put (w_r w1) = ir_put (w_r (b_w b)) /\ ir_left (w_r w1) = ir_left (w_r (b_w b))
    | ALeave w1 => exists R1 M1, mstepsF s6a_segs RNG (mkst R (zw tab_H) M s6a_rom) (mkst R1 (zw AddrA.f_ib_in) M1 s6a_rom)
        /\ ib_mframe v M M1 /\ agree_out [(NF + 32, 8)] M M1 /\ IBMEM v (bset_w b w1) I0 M1 /\ IBFIX v R1 /\ ir_have (w_r w1) = 0
        /\ w1 = pulls (Z.to_nat (ir_have (w_r (b_w b)))) (b_w b)
        /\ getr R1 27 = zw (ir_hold (w_r w1)) /\ getr R1 18 = zw (ir_bits (w_r w1)) /\ getr R1 21 = zw 0
        /\ getr R1 10 = zw CP /\ getr R1 11 = zw (NF + 32) /\ getr R1 1 = zw tab_R
        /\ getr R1 19 = zw (ir_bits (w_r w1))
        /\ (forall q, reg_in q [1; 10; 11; 12; 18; 19; 21; 27]%bv = false -> getr R1 q = getr R q)
        /\ 0 <= ir_bits (w_r w1) <= 13 /\ 0 <= ir_hold (w_r w1) < 2 ^ ir_bits (w_r w1)
        /\ ir_bits (w_r w1) = ir_bits (w_r (b_w b)) + 8 * ir_have (w_r (b_w b))
    | ARet _ _ => False
    end.
  Proof.
    fp_ctx v C RNG FP.
    induction k as [|k IH]; intros b I0 R M HM HF HV G10 G25 G24 Hb Hh Hin Hk.
    { exfalso. cbn in Hk. lia. }
    pose proof (bx_sp v C) as (Csp1 & Csp2 & Csp3 & Csp4). pose proof (bx_NF v C) as (CN1 & CN2 & CN3).
    pose proof (bx_CP v C) as (CC1 & CC2 & CC3). pose proof (bx_INP v C) as (CI1 & CI2 & CI3).
    pose proof (bx_NIN v C) as (NI1 & NI2 & NI3 & NI4).
    pose proof (bx_am v C) as (Am_C & Am_F & Am_N & Am_Z & Am_S & Am_P & Am_W & Am_I & Am_n & _).
    pose proof (fa_of_bounds (bc_sp v)) as (Fa1 & Fa2). unfold IB_SAVE, IB_NFR in *.
    pose proof HF as (F2 & F8 & F9 & F23 & F24 & F3 & F4 & F20). pose proof HV as (V26 & V18 & V21).
    pose proof (bm_fr _ _ _ _ HM) as Hfr.
    pose proof (bm_inrng _ _ _ _ HM) as (Hv0 & Hrng).
    destruct (Z.eq_dec (ir_have (w_r (b_w b))) 0) as [H0|H1].
    - (* no input: up to in() *)
      rewrite (needbits_k_leave k 14 (b_w b) ltac:(lia) H0).
      rewrite H0 in V21.
      destruct (tab_call RNG M R FA NF CP (ir_bits (w_r (b_w b))) F9 F23 G25 G10 V21 ltac:(lia) ltac:(lia) ltac:(lia)
                  ltac:(lia) ltac:(tb_fs) FpF)
        as (R1 & MS & R1_10 & R1_11 & R1_1 & R1_19 & FR1).
      exists R1, M. split; [exact MS|]. split; [apply ib_mframe_refl|]. split; [apply agree_out_refl|].
      split; [destruct b; exact HM|]. split; [unfold IBFIX; rewrite !FR1 by reflexivity; exact HF|].
      split; [exact H0|]. split; [rewrite H0; reflexivity|].
      rewrite !FR1 by reflexivity.
      split; [exact V26|]. split; [exact V18|]. split; [exact V21|].
      split; [exact R1_10|]. split; [exact R1_11|]. split; [exact R1_1|]. split; [exact R1_19|].
      split; [intros q Hq; apply FR1; eapply reg_in_sub; [| exact Hq]; reflexivity|].
      split; [exact Hb|]. split; [exact Hh | lia].
    - (* one byte off next *)
      rewrite (needbits_k_pull k 14 (b_w b) ltac:(lia) H1).
      set (x := I0 + ir_next (w_r (b_w b))) in *.
      assert (RNGb : exists P L, rng RNG P L /\ rng RNG (P / 2 ^ 3 + 2147450880) ((P + L - 1) / 2 ^ 3 - P / 2 ^ 3 + 1)
                      /\ 0 <= P /\ 0 < L /\ P + L <= 2 ^ 47 /\ P <= x < P + L /\ x + ir_have (w_r (b_w b)) <= P + L
                      /\ L < 2 ^ 31 /\ LayoutA.amem_rng P L /\ (P + L <= bc_NF v + 32 \/ bc_NF v + 40 <= P)
                      /\ shz s6a_segs M P L).
      { pose proof (bm_sh _ _ _ _ HM) as (_ & _ & _ & _ & _ & _ & ZI & ZN & _).
        destruct Hrng as [Hr | [Hr | Hr]]; [lia | exists (bc_NIN v), (bc_NN v) | exists (bc_INP v), (bc_INN v)].
        - assert (L0 : 0 < bc_NN v) by lia.
          pose proof (ptw_iv (bc_NIN v) (bc_NN v) (bc_NF v) 64 L0 ltac:(lia)
                        (fun y Hy => proj2 (proj2 (bx_d_sN v C y Hy)))) as D.
          assert (T : bc_NIN v + bc_NN v <= 2 ^ 47) by (clear - Am_n L0 NI1; unfold amem_rng, SHB, HIGHMEM_LO in Am_n; lia).
          split; [exact (fp_nin v RNG FP L0)|]. split; [exact (fp_shNIN v RNG FP L0)|].
          repeat split; try lia; [exact Am_n | exact (ZN L0)].
        - assert (L0 : 0 < bc_INN v) by lia.
          pose proof (ptw_iv (bc_INP v) (bc_INN v) (bc_NF v) 64 L0 ltac:(lia)
                        (fun y Hy => proj2 (proj2 (bx_d_sI v C y Hy)))) as D.
          assert (T : bc_INP v + bc_INN v <= 2 ^ 47) by (clear - Am_I L0 CI1; unfold amem_rng, SHB, HIGHMEM_LO in Am_I; lia).
          split; [exact (fp_inp v RNG FP L0)|]. split; [exact (fp_shINP v RNG FP L0)|].
          repeat split; try lia; [exact Am_I | exact (ZI L0)]. }
      destruct RNGb as (P & L & FpP & FpPs & HP & HL & HPL & Hx & Hxe & HL31 & AmP & DPN & Zp).
      assert (Hh31 : ir_have (w_r (b_w b)) < 2 ^ 31) by lia.
      pose proof (bm_in _ _ _ _ HM) as Min. pose proof (Min 0 ltac:(lia)) as Cby. cbv beta in Cby.
      rewrite Z.mul_0_r, !Z.add_0_r in Cby. fold x in Cby.
      pose proof (Hin 0 ltac:(lia)) as Hby. rewrite Z.add_0_r in Hby.
      assert (WN : forall y : word, bc_NF v + 32 <= bv_unsigned y < bc_NF v + 40 -> M y <> None)
        by (intros y Hy; apply (bm_map_N _ _ _ _ HM); unfold IB_NFR; lia).
      pose proof (ibmem_pull1 v C b I0 M HM ltac:(lia)) as HM1.
      assert (P0 : 0 < 2 ^ ir_bits (w_r (b_w b))) by (apply Z.pow_pos_nonneg; lia).
      assert (P13 : 2 ^ ir_bits (w_r (b_w b)) <= 2 ^ 13) by (apply Z.pow_le_mono_r; lia).
      assert (Ph : ir_hold (w_r (pull1 (b_w b)))
                   = ir_hold (w_r (b_w b)) + arr_get (ic_input (w_c (b_w b))) (ir_next (w_r (b_w b)))
                                             * 2 ^ ir_bits (w_r (b_w b))).
      { unfold pull1. cbn [w_r wset_r ir_hold]. unfold shl64. rewrite Z.shiftl_mul_pow2 by lia.
        rewrite (wrap64_id (_ * _)) by nia. apply wrap64_id. nia. }
      assert (Pb : ir_bits (w_r (pull1 (b_w b))) = ir_bits (w_r (b_w b)) + 8)
        by (unfold pull1; cbn [w_r wset_r ir_bits]; apply wrap32_id; lia).
      assert (Pv : ir_have (w_r (pull1 (b_w b))) = ir_have (w_r (b_w b)) - 1)
        by (unfold pull1; cbn [w_r wset_r ir_have]; apply wrap32_id; lia).
      assert (Pin : forall j, 0 <= j < ir_have (w_r (pull1 (b_w b))) ->
                    0 <= arr_get (ic_input (w_c (pull1 (b_w b)))) (ir_next (w_r (pull1 (b_w b))) + j) < 256).
      { intros j Hj. rewrite Pv in Hj. unfold pull1. cbn [w_c w_r wset_r ir_next].
        replace (ir_next (w_r (b_w b)) + 1 + j) with (ir_next (w_r (b_w b)) + (1 + j)) by lia. apply Hin. lia. }
      assert (Ph2 : 0 <= ir_hold (w_r (pull1 (b_w b))) < 2 ^ ir_bits (w_r (pull1 (b_w b)))).
      { rewrite Ph, Pb. rewrite Z.pow_add_r by lia. change (2 ^ 8) with 256.
        (*           A08 speed (    (2)): the nia over its own facts first, the whole context after *)
        first [ (clear - Hh Hby P0; nia) | nia ]. }
      destruct (Z_le_gt_dec (ir_bits (w_r (b_w b))) 5) as [B5|B6].
      + (* back to the head *)
        destruct (tab_step_h M R NF x (ir_hold (w_r (b_w b))) (ir_bits (w_r (b_w b)))
                    (arr_get (ic_input (w_c (b_w b))) (ir_next (w_r (b_w b)))) P L
                    F23 F24 V26 V18 G24 ltac:(lia) Hh ltac:(lia) Hby HP HL HPL Hx AmP Am_N DPN Zp (bm_next _ _ _ _ HM) Cby WN RNG FpN FpP FpPs
                    (ir_have (w_r (b_w b))) G10 V21 ltac:(lia) B5)
          as (R1 & MS1 & R1_26 & R1_18 & R1_10 & R1_21 & FR1).
        assert (HF1 : IBFIX v R1) by (unfold IBFIX; rewrite !FR1 by reflexivity; exact HF).
        assert (HV1 : IBVARS3 (pull1 (b_w b)) R1).
        { unfold IBVARS3. rewrite Ph, Pb, Pv. split; [exact R1_26|]. split; [exact R1_18| exact R1_21]. }
        specialize (IH (bset_w b (pull1 (b_w b))) I0 R1 _ HM1 HF1 HV1 ltac:(cbn [b_w bset_w]; rewrite Pb; exact R1_10)
                      ltac:(rewrite FR1 by reflexivity; exact G25) ltac:(rewrite FR1 by reflexivity; exact G24)
                      ltac:(cbn [b_w bset_w]; rewrite Pb; lia) Ph2 Pin ltac:(cbn [b_w bset_w]; rewrite Pb; lia)).
        cbn [b_w bset_w] in IH.
        destruct (NEEDBITS_k k 14 (pull1 (b_w b))) as [[] w2 | w2 | rc w2]; [| | exact IH].
        * destruct IH as (R2 & M2 & MS2 & MF2 & AG2 & HM2 & HF2 & HV2 & K2 & Hh2 & Hb2 & Hin2 & Ks2 & Kp2 & Kl2).
          exists R2, M2. split; [exact (mstepsF_trans s6a_segs RNG _ _ _ MS1 MS2)|].
          split; [eapply (ib_mframe_trans v); [| exact MF2]; tb_mf|].
          split; [eapply agree_out_trans; [| exact AG2]; tb_agn|].
          split; [exact HM2|]. split; [exact HF2|]. split; [exact HV2|].
          split; [intros q Hq; rewrite (K2 q Hq); exact (FR1 q Hq)|]. split; [exact Hh2|].
          split; [exact Hb2|]. split; [exact Hin2|]. split; [exact Ks2|]. split; [exact Kp2 | exact Kl2].
        * destruct IH as (R2 & M2 & MS2 & MF2 & AG2 & HM2 & HF2 & Hz2 & E2 & IH).
          exists R2, M2. split; [exact (mstepsF_trans s6a_segs RNG _ _ _ MS1 MS2)|].
          split; [eapply (ib_mframe_trans v); [| exact MF2]; tb_mf|].
          split; [eapply agree_out_trans; [| exact AG2]; tb_agn|].
          split; [exact HM2|]. split; [exact HF2|]. split; [exact Hz2|].
          split; [rewrite E2, Pv; replace (Z.to_nat (ir_have (w_r (b_w b)))) with (Datatypes.S (Z.to_nat (ir_have (w_r (b_w b)) - 1)))
                                    by lia; reflexivity|].
          destruct IH as (Q26 & Q18 & Q21 & Q10 & Q11 & Q1 & Q19 & QK & Qb & Qh & Qbits).
          split; [exact Q26|]. split; [exact Q18|]. split; [exact Q21|]. split; [exact Q10|].
          split; [exact Q11|]. split; [exact Q1|]. split; [exact Q19|].
          split; [intros q Hq; rewrite (QK q Hq); apply FR1; eapply reg_in_sub; [| exact Hq]; reflexivity|].
          split; [exact Qb|].
          split; [exact Qh|]. rewrite Qbits, Pb, Pv. lia.
      + (* the last byte: to the counts *)
        destruct (tab_step_e M R NF x (ir_hold (w_r (b_w b))) (ir_bits (w_r (b_w b)))
                    (arr_get (ic_input (w_c (b_w b))) (ir_next (w_r (b_w b)))) P L
                    F23 F24 V26 V18 G24 ltac:(lia) Hh ltac:(lia) Hby HP HL HPL Hx AmP Am_N DPN Zp (bm_next _ _ _ _ HM) Cby WN RNG FpN FpP FpPs
                    (ir_have (w_r (b_w b))) G10 V21 ltac:(lia) ltac:(lia))
          as (R1 & MS1 & R1_26 & R1_18 & R1_21 & FR1).
        rewrite (needbits_k_done k 14 (pull1 (b_w b)) ltac:(lia)).
        exists R1, (wbytes M (zw (bc_NF v + 32)) (Z_to_le_bytes 8 (x + 1))).
        split; [exact MS1|].
        split; [tb_mf|]. split; [tb_agn|].
        split; [exact HM1|]. split; [unfold IBFIX; rewrite !FR1 by reflexivity; exact HF|].
        split.
        { unfold IBVARS3. rewrite Ph, Pb, Pv. split; [exact R1_26|]. split; [exact R1_18| exact R1_21]. }
        split; [exact FR1|].
        split; [exact Ph2|]. split; [lia|]. split; [exact Pin|]. split; [reflexivity|]. split; reflexivity.
  Qed.
End Need.
End FXG.
