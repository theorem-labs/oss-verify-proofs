(* ZIB_A, arm group LEN (g-residue,           ): LEN's slow symbol over the walk's relation on the dsl ASan image,
   second part: ls_second, the second level from here (ls_B) on a link h1 at index i1: the link's entry
   (IbA_LenSym2b.ls_link: to ls_B2 when no byte is needed, else the loop IbA_LenSym4a.ls_loop2), to the second level's
   hit (ls_B2) or to in()'s entry (ra = ls_R2). DECODE2 is DECODE_k 8 with ls_idx2 h1 and need h1.bits + here.bits.
   zlib 1.4 (unit-d           ): IBVARS3S; s3 = &lencode's shadow, s8 = h1.bits (1.3.1: s8 / s3 the other way). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState InflateArms InfBack InflateGarbBase InflateInv InflateInvTab.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Segs6a ShadowE1.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.J6S Require Import InflMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require ZArmsGen.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.J6BP Require Import IbA_LenSp. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6BP Require Import IbA_LenSym2p. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6BP Require Import IbA_LenSym0p. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6BP Require Import IbA_LenTabp.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbCtx6a IbLib6a IbMem6a IbIn6a IbFp6a IbA_Sto6a IbA_LenTaba IbA_LenFast2a IbA_LenSym1a IbA_LenSym2b IbA_LenSym2d IbA_LenSym3a IbA_LenSym4a.
Import ListNotations.
Local Open Scope Z_scope.
#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Local Ltac fsl Hfr :=
  apply (ib_fslot _ _); [exact Hfr | unfold ib_fslots; cbn [In]; repeat (first [left; reflexivity | right])].

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.
Section Second.
  Variable v : ibcv.
  Hypothesis C : ibctx v.
  Variable RNG : footprint.
  Hypothesis FP : IBFP v RNG.
  Local Abbreviation S := (bc_S v). Local Abbreviation FA := (fa_of (bc_sp v)).
  Local Abbreviation NF := (bc_NF v). Local Abbreviation CP := (bc_CP v).

  Lemma ls_second : forall (b : ibst) (I0 : Z) (R : bvmap 5 word) (M : word -> option byte) (h1 i1 : Z),
    IBMEM v b I0 M -> IBFIXL v R -> IBVARS3S (b_w b) R ->
    getr R 19 = zw ((S + 120) / 2 ^ 3 + 2147450880) ->
    getr R 10 = zw (ib_codeptr v (is_lencode (w_s (b_w b))) + 4 * i1) -> getr R 24 = zw (code_bits h1) ->
    cell s6a_segs M (FA + 392) 8 (ir_left (w_r (b_w b))) ->
    is_mode (w_s (b_w b)) = LEN -> ib_cofs (is_lencode (w_s (b_w b))) ->
    h1 = cat (is_codes (w_s (b_w b))) (is_lencode (w_s (b_w b))) i1 -> 0 <= i1 < cext (is_lencode (w_s (b_w b))) ->
    1 <= code_op h1 -> code_bits h1 + code_op h1 <= 15 ->
    (forall h', 0 <= h' -> 0 <= ls_idx2 h1 h' < cext (is_lencode (w_s (b_w b)))
       /\ code_bits h1 + code_bits (cat (is_codes (w_s (b_w b))) (is_lencode (w_s (b_w b))) (ls_idx2 h1 h')) <= 15) ->
    0 <= ir_hold (w_r (b_w b)) < 2 ^ ir_bits (w_r (b_w b)) -> code_bits h1 <= ir_bits (w_r (b_w b)) < 64 ->
    (forall j, 0 <= j < ir_have (w_r (b_w b)) ->
               0 <= arr_get (ic_input (w_c (b_w b))) (ir_next (w_r (b_w b)) + j) < 256) ->
    match DECODE2 (is_lencode (w_s (b_w b))) h1 (b_w b) with
    | ARun h2 w2 => exists R2 M2,
        mstepsF s6a_segs RNG (mkst R (zw ls_B) M s6a_rom) (mkst R2 (zw ls_B2) M2 s6a_rom)
        /\ ib_mframe v M M2 /\ agree_out [(NF + 32, 8)] M M2 /\ IBMEM v (bset_w b w2) I0 M2 /\ IBFIXL v R2
        /\ IBVARS3S w2 R2
        /\ getr R2 19 = zw ((S + 120) / 2 ^ 3 + 2147450880) /\ getr R2 24 = zw (code_bits h1)
        /\ getr R2 10 = zw (ib_codeptr v (is_lencode (w_s (b_w b))) + 4 * ls_idx2 h1 (ir_hold (w_r w2)))
        /\ getr R2 12 = zw (code_bits h2)
        /\ cell s6a_segs M2 (FA + 392) 8 (ir_left (w_r w2))
        /\ w_s w2 = w_s (b_w b) /\ w_c w2 = w_c (b_w b)
        /\ ir_put (w_r w2) = ir_put (w_r (b_w b)) /\ ir_left (w_r w2) = ir_left (w_r (b_w b))
        /\ 0 <= ir_hold (w_r w2) < 2 ^ ir_bits (w_r w2) /\ 0 <= ir_bits (w_r w2) < 64
        /\ h2 = cat (is_codes (w_s (b_w b))) (is_lencode (w_s (b_w b))) (ls_idx2 h1 (ir_hold (w_r w2)))
        /\ code_bits h1 + code_bits h2 <= ir_bits (w_r w2)
        /\ (forall j, 0 <= j < ir_have (w_r w2) -> 0 <= arr_get (ic_input (w_c w2)) (ir_next (w_r w2) + j) < 256)
    | ALeave w2 => exists R2 M2,
        mstepsF s6a_segs RNG (mkst R (zw ls_B) M s6a_rom) (mkst R2 (zw AddrA.f_ib_in) M2 s6a_rom)
        /\ ib_mframe v M M2 /\ IBMEM v (bset_w b w2) I0 M2 /\ IBFIXL v R2
        /\ ir_have (w_r w2) = 0 /\ cell s6a_segs M2 (FA + 392) 8 (ir_left (w_r w2))
        /\ getr R2 10 = zw CP /\ getr R2 11 = zw (NF + 32) /\ getr R2 1 = zw OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA.IbA_LenSym2d.ls_R2
    | ARet _ _ => False
    end.
  Proof using C FP.
    intros b I0 R M h1 i1 HM HF HV G19 G10 G22 C400 Hm Hcofs Eh1 Hi1 Hop Hbo L2 Hh Hb Hin.
    pose proof (bx_sp v C) as (Csp1 & Csp2 & Csp3 & Csp4). pose proof (bx_S v C) as (CS1 & CS2 & CS3).
    pose proof (bx_am v C) as (Am_C & Am_F & Am_N & Am_Z & Am_S & _).
    pose proof (fa_of_bounds (bc_sp v)) as (Fa1 & Fa2).
    unfold IB_SAVE, IB_NFR in *.
    assert (S47 : S + 7176 <= 2 ^ 47) by (clear - Am_S; unfold amem_rng, SHB, HIGHMEM_LO in Am_S; lia).
    pose proof HF as (F2 & F8 & F9 & F23 & F24 & F3 & F4).
    pose proof HV as (V26 & V18 & V21).
    pose proof (bm_fr _ _ _ _ HM) as Hfr.
    pose proof (bm_sh _ _ _ _ HM) as (_ & _ & ZS & _).
    destruct (bm_tabs _ _ _ _ HM Hm) as (C104 & _ & C120 & _ & _).
    destruct (iba_tab_cells v C _ M _ (bm_rod _ _ _ _ HM) (bm_arrs _ _ _ _ HM) Hcofs) as (TAB & TABr & TA0 & TAn).
    destruct (iba_tab_sh v C RNG M _ FP (bm_sh _ _ _ _ HM) Hcofs ltac:(lia)) as (AmA & ZA & RA & RAsh).
    pose proof (code_bits_range h1) as Rb1. pose proof (code_op_range h1) as Ro1.
    assert (Hh64 : 0 <= ir_hold (w_r (b_w b)) < 2 ^ 64)
      by (assert (2 ^ ir_bits (w_r (b_w b)) <= 2 ^ 64) by (apply Z.pow_le_mono_r; lia); lia).
    destruct (L2 (ir_hold (w_r (b_w b))) ltac:(lia)) as (Ix2 & Bs2).
    pose proof (code_bits_range (cat (is_codes (w_s (b_w b))) (is_lencode (w_s (b_w b)))
                                     (ls_idx2 h1 (ir_hold (w_r (b_w b)))))) as Rb2.
    change (DECODE2 (is_lencode (w_s (b_w b))) h1 (b_w b))
      with (DECODE_k 8 (is_lencode (w_s (b_w b))) (ls_idx2 h1) (fun here => wrap32 (code_bits h1 + code_bits here))
              (b_w b)).
    subst h1.
    destruct (Z_le_gt_dec (code_bits (cat (is_codes (w_s (b_w b))) (is_lencode (w_s (b_w b))) i1)
                           + code_bits (cat (is_codes (w_s (b_w b))) (is_lencode (w_s (b_w b)))
                                          (ls_idx2 (cat (is_codes (w_s (b_w b))) (is_lencode (w_s (b_w b))) i1)
                                             (ir_hold (w_r (b_w b))))))
                          (ir_bits (w_r (b_w b)))) as [Hit2|Miss2].
    - rewrite decode_k_hit by (cbv beta; rewrite code_at_cat, wrap32_id by lia; exact Hit2).
      rewrite code_at_cat.
      destruct (ls_link M R FA S (ib_codeptr v (is_lencode (w_s (b_w b)))) (cext (is_lencode (w_s (b_w b)))) i1
                  (ir_hold (w_r (b_w b))) (ir_bits (w_r (b_w b))) (cat (is_codes (w_s (b_w b))) (is_lencode (w_s (b_w b))))
                  RNG F9 G10 G22 V26 V18 F24 G19 ltac:(lia) ltac:(lia) TA0 TAn Hi1 ltac:(lia) Hbo Hh64 Hb ltac:(lia)
                  Am_S AmA ZS ZA TAB ltac:(fsl Hfr) C104 (fp_frame472 v RNG FP C) (fp_S v RNG FP) (fp_shS v RNG FP C)
                  RA RAsh true Hit2)
        as (R2 & MS2 & R2_10 & R2_12 & R2_22 & R2_26 & _ & FR2).
      exists R2, M. split; [exact MS2|]. split; [apply ib_mframe_refl|]. split; [apply agree_out_refl|].
      split; [destruct b; exact HM|].
      split; [unfold IBFIXL; rewrite !FR2 by reflexivity; exact HF|].
      split; [unfold IBVARS3S; rewrite !FR2 by reflexivity; exact HV|].
      split; [rewrite FR2 by reflexivity; exact G19|]. split; [rewrite FR2 by reflexivity; exact G22|].
      split; [exact R2_10|]. split; [exact R2_12|]. split; [exact C400|].
      split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
      split; [exact Hh|]. split; [lia|]. split; [reflexivity|]. split; [exact Hit2 | exact Hin].
    - apply Z.gt_lt in Miss2.
      destruct (ls_link M R FA S (ib_codeptr v (is_lencode (w_s (b_w b)))) (cext (is_lencode (w_s (b_w b)))) i1
                  (ir_hold (w_r (b_w b))) (ir_bits (w_r (b_w b))) (cat (is_codes (w_s (b_w b))) (is_lencode (w_s (b_w b))))
                  RNG F9 G10 G22 V26 V18 F24 G19 ltac:(lia) ltac:(lia) TA0 TAn Hi1 ltac:(lia) Hbo Hh64 Hb ltac:(lia)
                  Am_S AmA ZS ZA TAB ltac:(fsl Hfr) C104 (fp_frame472 v RNG FP C) (fp_S v RNG FP) (fp_shS v RNG FP C)
                  RA RAsh false Miss2)
        as (R2 & MS2 & R2_10 & R2_12 & R2_22 & R2_26 & R2_20 & FR2).
      specialize (R2_20 eq_refl).
      assert (HF2 : IBFIXL v R2) by (unfold IBFIXL; rewrite !FR2 by reflexivity; exact HF).
      assert (HV2 : IBVARS3S (b_w b) R2) by (unfold IBVARS3S; rewrite !FR2 by reflexivity; exact HV).
      pose proof (ls_loop2 v C RNG FP 7 b I0 R2 M (cat (is_codes (w_s (b_w b))) (is_lencode (w_s (b_w b))) i1) i1
                    HM HF2 HV2 ltac:(rewrite FR2 by reflexivity; exact G19) R2_20 R2_22
                    ltac:(rewrite FR2 by reflexivity; exact G22) R2_26 C400 Hm Hcofs eq_refl Hi1 Hop Hbo L2 Hh Hb Hin
                    ltac:(change (Z.of_nat (Datatypes.S 7)) with 8; lia) Miss2) as LP.
      destruct (DECODE_k 8 (is_lencode (w_s (b_w b))) (ls_idx2 (cat (is_codes (w_s (b_w b))) (is_lencode (w_s (b_w b))) i1))
                  (fun here => wrap32 (code_bits (cat (is_codes (w_s (b_w b))) (is_lencode (w_s (b_w b))) i1)
                                       + code_bits here)) (b_w b))
        as [h2 w2 | w2 | rc w2]; [| | exact LP].
      + destruct LP as (R3 & M3 & MS3 & MF3 & AO3 & HM3 & HF3 & HV3 & Q19 & Q20 & Q22 & Q24 & Q26 & Q10 & Q12 & Q400
                        & Es & Ec & Ep & El & Hh2 & Hb2 & Eh2 & Hcb2 & Hin2).
        exists R3, M3. split; [exact (mstepsF_trans s6a_segs RNG _ _ _ MS2 MS3)|].
        split; [exact MF3|]. split; [exact AO3|]. split; [exact HM3|]. split; [exact HF3|]. split; [exact HV3|].
        split; [exact Q19|]. split; [exact Q24|]. split; [exact Q10|]. split; [exact Q12|]. split; [exact Q400|].
        split; [exact Es|]. split; [exact Ec|]. split; [exact Ep|]. split; [exact El|]. split; [exact Hh2|].
        split; [exact Hb2|]. split; [exact Eh2|]. split; [exact Hcb2 | exact Hin2].
      + destruct LP as (R3 & M3 & MS3 & MF3 & AO3 & HM3 & HF3 & Hz3 & Q400 & Q10 & Q11 & Q1).
        exists R3, M3. split; [exact (mstepsF_trans s6a_segs RNG _ _ _ MS2 MS3)|].
        split; [exact MF3|]. split; [exact HM3|]. split; [exact HF3|]. split; [exact Hz3|]. split; [exact Q400|].
        split; [exact Q10|]. split; [exact Q11 | exact Q1].
  Qed.
End Second.
End FXG.
