(* ZIB_A, arm group Type (g-residue,           ): TYPE with last = 0 on the dsl ASan image, the cases that need no
   in() call (the twins of J6BP/IbA_Typep.type_arm_A and IbA_Type4p.type_arm_B): bits >= 3 straight to the switch
   (type_arm_A); bits < 3 with have > 0, one PULLBYTE through ASan's shadow check of the input byte, then the switch
   (type_arm_B). Both end in IbA_Type4a.type_join.
   zlib 1.4 (unit-d           ): IBARM / IBVARS at 1.4 (s4, s10 = in(), a2 = W + put); type_pre0 leaves s3 = left;
   the pull saves put in s6 (IbA_Type2a); type_join takes IBFIXL, s10 and s3, and put's bound (a premise here). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbFp6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState InflateArms InfBack.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require DAImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Segs6a ShadowE1 ShadowSym.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.J6S Require Import InflMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require ZArmsGen.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbCtx6a IbLib6a IbMem6a IbIn6a IbA_Type1a IbA_Type2a IbA_Type3a IbA_Type4a.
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

Section TypeA.
  Variable v : ibcv.
  Hypothesis C : ibctx v.
  Variable RNG : footprint.
  Hypothesis FP : IBFP v RNG.
  Local Abbreviation FA := (fa_of (bc_sp v)).
  Local Abbreviation S := (bc_S v).

  (** last = 0, bits >= 3 at entry: the head of the arm (+0x3dc, last loaded), NEEDBITS(3) a no-op, the switch *)
  Lemma type_arm_A : forall (b : ibst) (I0 : Z) (R : bvmap 5 word) (M : word -> option byte),
    IBMEM v b I0 M -> IBARM v R -> IBVARS v (b_w b) R ->
    cell s6a_segs M (FA + 392) 8 (ir_left (w_r (b_w b))) ->
    is_mode (w_s (b_w b)) = TYPE -> is_last (w_s (b_w b)) = 0 ->
    0 <= ir_hold (w_r (b_w b)) < 2 ^ 64 -> 3 <= ir_bits (w_r (b_w b)) < 64 -> 0 <= ir_left (w_r (b_w b)) < 2 ^ 63 ->
    0 <= ir_put (w_r (b_w b)) <= bc_WN v ->
    exists R' M', mstepsF s6a_segs RNG (mkst R (zw (pcb_arm TYPE)) M s6a_rom) (mkst R' (zw pcb_disp) M' s6a_rom)
      /\ ib_arm_post v (back_step ZArmsGen.ib_in ZArmsGen.ib_out b) M R' M' pcb_disp.
  Proof.
    intros b I0 R M HM HA HV CL Hm Hl Hh Hb Hlf Hput.
    pose proof (bx_sp v C) as (Csp1 & Csp2 & Csp3 & Csp4). pose proof (bx_S v C) as (CS1 & CS2 & CS3).
    pose proof (bx_CP v C) as (CC1 & CC2 & CC3).
    pose proof (bx_am v C) as (Am_C & Am_F & Am_N & Am_Z & Am_S & _).
    pose proof (fa_of_bounds (bc_sp v)) as (Fa1 & Fa2). unfold IB_SAVE in *.
    assert (S47 : S + 7176 <= 2 ^ 47) by (clear - Am_S; unfold amem_rng, SHB, HIGHMEM_LO in Am_S; lia).
    destruct HA as (HF & A20 & A26 & A19 & A24).
    pose proof HF as (F2 & F8 & F9 & F23 & F25 & F3 & F4 & F22).
    pose proof HV as (V27 & V18 & V21 & V12).
    pose proof (bm_fr _ _ _ _ HM) as Hfr.
    pose proof (bm_sh _ _ _ _ HM) as (_ & _ & ZS & _).
    assert (Sh12 : cell s6a_segs M (shadow_of (S + 12)) 1 0)
      by (apply (shz0_cell s6a_segs M S 7176); [lia | lia | lia | exact ZS | lia]).
    pose proof (bm_last _ _ _ _ HM) as Cl. rewrite Hl in Cl.
    destruct (type_pre0 RNG M R FA S (ir_left (w_r (b_w b))) F9
                ltac:(lia) ltac:(lia) Hlf ltac:(tj_fs) Sh12 ltac:(tj_fs) Cl CL
                (fp_frame472 v RNG FP C) (fp_S v RNG FP) (fp_shS v RNG FP C))
      as (R1 & MS1 & R1_19 & FR1).
    destruct (type_nb_skip RNG M R1 (ir_bits (w_r (b_w b))) ltac:(rewrite FR1 by reflexivity; exact V18) ltac:(lia))
      as (R2 & MS2 & FR2).
    destruct (back_type_am_hdr (b_w b) (b_w b) Hl (needbits3_noop (b_w b) ltac:(lia)) ltac:(lia) Hh)
      as (w' & AM & Ec & Es & Eh & Eb & Enx & Ehv & Ept & Elf).
    rewrite (back_step_type_run b w' Hm AM).
    destruct b as [w i o]. cbn [b_w b_i b_o] in *.
    destruct (type_join v C RNG FP (mkB w i o) w I0 R2 M HM
                ltac:(unfold IBFIXL; rewrite !FR2 by reflexivity; rewrite !FR1 by reflexivity; repeat split; assumption)
                ltac:(rewrite FR2, FR1 by reflexivity; exact A26) ltac:(rewrite FR2 by reflexivity; exact R1_19)
                ltac:(unfold IBVARS; cbv zeta; rewrite !FR2 by reflexivity; rewrite !FR1 by reflexivity; exact HV)
                Hl Hb Hh Hlf Hput w' Ec Es Eh Eb Enx Ehv Ept Elf)
      as (R' & M' & MS3 & MF & HM' & HH' & HV' & HC').
    exists R', M'. split; [exact (mstepsF_trans s6a_segs RNG _ _ _ MS1 (mstepsF_trans s6a_segs RNG _ _ _ MS2 MS3))|].
    unfold ib_arm_post. split; [exact MF|]. split; [reflexivity|]. split; [exists I0; exact HM'|].
    exact (conj HH' (conj HV' HC')).
  Qed.

  (** last = 0, bits < 3, have > 0: the head, one PULLBYTE (next's byte, its shadow checked), the switch *)
  Lemma type_arm_B : forall (b : ibst) (I0 : Z) (R : bvmap 5 word) (M : word -> option byte),
    IBMEM v b I0 M -> IBARM v R -> IBVARS v (b_w b) R ->
    cell s6a_segs M (FA + 392) 8 (ir_left (w_r (b_w b))) ->
    is_mode (w_s (b_w b)) = TYPE -> is_last (w_s (b_w b)) = 0 ->
    0 <= ir_bits (w_r (b_w b)) < 3 -> 0 <= ir_hold (w_r (b_w b)) < 2 ^ ir_bits (w_r (b_w b)) ->
    0 < ir_have (w_r (b_w b)) -> 0 <= arr_get (ic_input (w_c (b_w b))) (ir_next (w_r (b_w b))) < 256 ->
    0 <= ir_left (w_r (b_w b)) < 2 ^ 63 -> 0 <= ir_put (w_r (b_w b)) <= bc_WN v ->
    exists R' M', mstepsF s6a_segs RNG (mkst R (zw (pcb_arm TYPE)) M s6a_rom) (mkst R' (zw pcb_disp) M' s6a_rom)
      /\ ib_arm_post v (back_step ZArmsGen.ib_in ZArmsGen.ib_out b) M R' M' pcb_disp.
  Proof.
    intros b I0 R M HM HA HV CL Hm Hl Hb Hh Hhv Hby Hlf Hput.
    pose proof (bx_W v C) as (CW1 & CW2 & CW3).
    pose proof (bx_sp v C) as (Csp1 & Csp2 & Csp3 & Csp4). pose proof (bx_S v C) as (CS1 & CS2 & CS3).
    pose proof (bx_CP v C) as (CC1 & CC2 & CC3). pose proof (bx_NF v C) as (CNF1 & CNF2 & CNF3).
    pose proof (bx_INP v C) as (CI1 & CI2 & CI3). pose proof (bx_NIN v C) as (CN1 & CN2 & CN3 & CN4).
    pose proof (bx_am v C) as (Am_C & Am_F & Am_N & Am_Z & Am_S & Am_P & Am_W & Am_I & Am_n & _).
    pose proof (fa_of_bounds (bc_sp v)) as (Fa1 & Fa2). pose proof (bx_d_fN v C) as DfN. unfold IB_SAVE, IB_NFR in *.
    assert (S47 : S + 7176 <= 2 ^ 47) by (clear - Am_S; unfold amem_rng, SHB, HIGHMEM_LO in Am_S; lia).
    destruct HA as (HF & A20 & A26 & A19 & A24).
    pose proof HF as (F2 & F8 & F9 & F23 & F25 & F3 & F4 & F22). pose proof HV as (V27 & V18 & V21 & V12).
    pose proof (bm_fr _ _ _ _ HM) as Hfr.
    pose proof (bm_sh _ _ _ _ HM) as (_ & _ & ZS & _ & _ & _ & ZI & ZN & _).
    assert (Sh12 : cell s6a_segs M (shadow_of (S + 12)) 1 0)
      by (apply (shz0_cell s6a_segs M S 7176); [lia | lia | lia | exact ZS | lia]).
    pose proof (bm_last _ _ _ _ HM) as Cl. rewrite Hl in Cl.
    set (x := I0 + ir_next (w_r (b_w b))).
    (* the input byte's buffer: the window of next_in the caller gave (NIN) or the one in() last served (INP) *)
    pose proof (bm_inrng _ _ _ _ HM) as (Hh0 & Hr). fold x in Hr.
    assert (BUF : exists P L, (rng RNG P L /\ rng RNG (P / 2 ^ 3 + 2147450880) ((P + L - 1) / 2 ^ 3 - P / 2 ^ 3 + 1))
                    /\ 0 <= P /\ 0 < L /\ P + L <= 2 ^ 47 /\ P <= x < P + L /\ x + ir_have (w_r (b_w b)) <= P + L
                    /\ L < 2 ^ 31 /\ LayoutA.amem_rng P L /\ (P + L <= bc_NF v + 32 \/ bc_NF v + 40 <= P)
                    /\ shz s6a_segs M P L).
    { destruct Hr as [Hr | [Hr | Hr]]; [lia | exists (bc_NIN v), (bc_NN v) | exists (bc_INP v), (bc_INN v)].
      - assert (L0 : 0 < bc_NN v) by lia.
        pose proof (ptw_iv (bc_NIN v) (bc_NN v) (bc_NF v) 64 L0 ltac:(lia)
                      (fun y Hy => proj2 (proj2 (bx_d_sN v C y Hy)))) as D.
        assert (T : bc_NIN v + bc_NN v <= 2 ^ 47) by (clear - Am_n L0 CN1; unfold amem_rng, SHB, HIGHMEM_LO in Am_n; lia).
        split; [exact (conj (fp_nin v RNG FP L0) (fp_shNIN v RNG FP L0))|].
        repeat split; try lia; [exact Am_n | exact (ZN L0)].
      - assert (L0 : 0 < bc_INN v) by lia.
        pose proof (ptw_iv (bc_INP v) (bc_INN v) (bc_NF v) 64 L0 ltac:(lia)
                      (fun y Hy => proj2 (proj2 (bx_d_sI v C y Hy)))) as D.
        assert (T : bc_INP v + bc_INN v <= 2 ^ 47) by (clear - Am_I L0 CI1; unfold amem_rng, SHB, HIGHMEM_LO in Am_I; lia).
        split; [exact (conj (fp_inp v RNG FP L0) (fp_shINP v RNG FP L0))|].
        repeat split; try lia; [exact Am_I | exact (ZI L0)]. }
    destruct BUF as (P & L & (Rp & Rpsh) & HP & HL & HPL & Hx & Hxe & HL31 & AmP & DPN & Zp).
    pose proof (bm_in _ _ _ _ HM) as Min. pose proof (Min 0 ltac:(lia)) as Cby. cbv beta in Cby.
    rewrite Z.mul_0_r, !Z.add_0_r in Cby. fold x in Cby.
    assert (P4 : 2 ^ ir_bits (w_r (b_w b)) <= 4) by (apply (Z.pow_le_mono_r 2 _ 2); lia).
    assert (P0 : 0 < 2 ^ ir_bits (w_r (b_w b))) by (apply Z.pow_pos_nonneg; lia).
    destruct (type_pre0 RNG M R FA S (ir_left (w_r (b_w b))) F9
                ltac:(lia) ltac:(lia) Hlf ltac:(tj_fs) Sh12 ltac:(tj_fs) Cl CL
                (fp_frame472 v RNG FP C) (fp_S v RNG FP) (fp_shS v RNG FP C))
      as (R1 & MS1 & R1_19 & FR1).
    assert (WN : forall y : word, bc_NF v + 32 <= bv_unsigned y < bc_NF v + 40 -> M y <> None)
      by (intros y Hy; apply (bm_map_N _ _ _ _ HM); unfold IB_NFR; lia).
    assert (Hov : ir_hold (w_r (b_w b)) + arr_get (ic_input (w_c (b_w b))) (ir_next (w_r (b_w b)))
                                          * 2 ^ ir_bits (w_r (b_w b)) < 2 ^ 64) by nia.
    destruct (type_nb_byte RNG M R1 (bc_NF v) x (ir_hold (w_r (b_w b))) (ir_bits (w_r (b_w b))) (ir_have (w_r (b_w b)))
                (arr_get (ic_input (w_c (b_w b))) (ir_next (w_r (b_w b)))) P L (bc_W v + ir_put (w_r (b_w b)))
                ltac:(rewrite FR1 by reflexivity; exact F23) ltac:(rewrite FR1 by reflexivity; exact F25)
                ltac:(rewrite FR1 by reflexivity; exact V27) ltac:(rewrite FR1 by reflexivity; exact V18)
                ltac:(rewrite FR1 by reflexivity; exact V21) ltac:(rewrite FR1 by reflexivity; exact V12)
                ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) Hby ltac:(lia) HP HL HPL Hx Hov AmP Am_N DPN Zp
                (bm_next _ _ _ _ HM) Cby WN (fp_nfslot v RNG FP) Rp Rpsh)
      as (R2 & MS2 & R2_27 & R2_18 & R2_21 & R2_12 & FR2).
    pose proof (ibmem_pull1 v C b I0 M HM Hhv) as HM1.
    assert (Ph : ir_hold (w_r (pull1 (b_w b)))
                 = ir_hold (w_r (b_w b)) + arr_get (ic_input (w_c (b_w b))) (ir_next (w_r (b_w b)))
                                           * 2 ^ ir_bits (w_r (b_w b))).
    { unfold pull1. cbn [w_r wset_r ir_hold]. unfold shl64. rewrite Z.shiftl_mul_pow2 by lia.
      rewrite (wrap64_id (_ * _)) by nia. apply wrap64_id. nia. }
    assert (Ph64 : 0 <= ir_hold (w_r (pull1 (b_w b))) < 2 ^ 64)
      by (unfold pull1; cbn [w_r wset_r ir_hold]; apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel.ZIface.wrap64_range).
    assert (Pb : ir_bits (w_r (pull1 (b_w b))) = ir_bits (w_r (b_w b)) + 8)
      by (unfold pull1; cbn [w_r wset_r ir_bits]; apply wrap32_id; lia).
    assert (Pv : ir_have (w_r (pull1 (b_w b))) = ir_have (w_r (b_w b)) - 1)
      by (unfold pull1; cbn [w_r wset_r ir_have]; apply wrap32_id; lia).
    (* zlib 1.4: s6 holds put across the pull (IBFIX's s6 = strm comes back at the join), a2 = put again *)
    assert (HF2 : IBFIXL v R2)
      by (unfold IBFIXL; rewrite !FR2 by reflexivity; rewrite !FR1 by reflexivity; repeat split; assumption).
    assert (HV2 : IBVARS v (pull1 (b_w b)) R2).
    { unfold IBVARS. cbv zeta. rewrite Ph, Pb, Pv. split; [exact R2_27|]. split; [exact R2_18|].
      split; [exact R2_21 | exact R2_12]. }
    destruct (back_type_am_hdr (b_w b) (pull1 (b_w b)) Hl (needbits3_pull (b_w b) ltac:(lia) ltac:(lia))
                ltac:(rewrite Pb; lia) Ph64) as (w' & AM & Ec & Es & Eh & Eb & Enx & Ehv & Ept & Elf).
    destruct (type_join v C RNG FP b (pull1 (b_w b)) I0 R2 _ HM1 HF2
                ltac:(rewrite FR2, FR1 by reflexivity; exact A26) ltac:(rewrite FR2 by reflexivity; exact R1_19) HV2
                Hl ltac:(rewrite Pb; lia) Ph64 Hlf Hput w' Ec Es Eh Eb Enx Ehv Ept Elf)
      as (R' & M' & MS3 & MF & HM' & HH' & HV' & HC').
    exists R', M'. split; [exact (mstepsF_trans s6a_segs RNG _ _ _ MS1 (mstepsF_trans s6a_segs RNG _ _ _ MS2 MS3))|].
    rewrite (back_step_type_run b w' Hm AM).
    unfold ib_arm_post. split; [eapply (ib_mframe_trans v); [| exact MF]; tj_mf|].
    split; [reflexivity|]. split; [exists I0; exact HM'|].
    exact (conj HH' (conj HV' HC')).
  Qed.
End TypeA.
End FXG.
