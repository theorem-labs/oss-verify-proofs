(* ZIB_A, arm group LEN (g-residue,           ): the distance symbol over the walk's relation on the dsl ASan image (the
   twin of the first part of                ), first part: ds_first, from the distance code dist_S (after the length's
   extra bits) through the first level: the entry (IbA_DistSym1a.ds_entry) and, on a miss, the loop
   (IbA_DistSym3a.ds_loop1), to here (dist_B) or to in()'s entry.
   zlib 1.4 (G, subagent of           ,           ): dist_S = + 0x1b48 (IbA_DistPre). The premises are IBFIXL and
   IbA_Sto6a.IBVARS3S (a2 is a temporary on the length's extra-bits path and the first-level loop uses s6 for its bit
   count, so neither IBFIX's s6 nor IBVARS's a2 is asked or promised here), and ONE NEW premise: x24 = S + 140, the
   address of distbits, which + 0x1964 `ld s8,120(s1)` loads on every length path before dist_S (unit-d's boundary
   post of          ). The posts are IBFIXL / IBVARS3S. Edition b: the hit post also keeps s4 (x20, the shadow
   address of state->mode through the distance half). *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.J6BP Require Import IbA_LenSp. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6BP Require Import IbA_LenSym0p. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6BP Require Import IbA_LenTabp.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbCtx6a IbLib6a IbMem6a IbIn6a IbFp6a IbA_Sto6a IbA_LenTaba IbA_LenFast2a IbA_DistPre IbA_DistSym1a IbA_DistSym1c IbA_DistSym3a.
Import ListNotations.
Local Open Scope Z_scope.
#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Local Ltac fsl Hfr :=
  apply (ib_fslot _ _); [exact Hfr | unfold ib_fslots; cbn [In]; repeat (first [left; reflexivity | right])].

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.
Section First.
  Variable v : ibcv.
  Hypothesis C : ibctx v.
  Variable RNG : footprint.
  Hypothesis FP : IBFP v RNG.
  Local Abbreviation S := (bc_S v). Local Abbreviation FA := (fa_of (bc_sp v)).
  Local Abbreviation NF := (bc_NF v). Local Abbreviation CP := (bc_CP v).

  Lemma ds_first : forall (b : ibst) (I0 : Z) (R : bvmap 5 word) (M : word -> option byte) (ext : Z),
    IBMEM v b I0 M -> IBFIXL v R -> IBVARS3S (b_w b) R -> getr R 24 = zw (S + 140) ->
    is_mode (w_s (b_w b)) = LEN ->
    cell s6a_segs M (FA + 392) 8 (ir_left (w_r (b_w b))) ->
    tab_ok DISTS (cat (is_codes (w_s (b_w b))) (is_distcode (w_s (b_w b)))) (is_distbits (w_s (b_w b))) ext = true ->
    ext <= cext (is_distcode (w_s (b_w b))) -> ib_cofs (is_distcode (w_s (b_w b))) ->
    0 <= ir_hold (w_r (b_w b)) < 2 ^ ir_bits (w_r (b_w b)) -> 0 <= ir_bits (w_r (b_w b)) < 64 ->
    (forall j, 0 <= j < ir_have (w_r (b_w b)) ->
               0 <= arr_get (ic_input (w_c (b_w b))) (ir_next (w_r (b_w b)) + j) < 256) ->
    match DECODE1 (is_distcode (w_s (b_w b))) (is_distbits (w_s (b_w b))) (b_w b) with
    | ARun h1 w1 => exists R1 M1,
        mstepsF s6a_segs RNG (mkst R (zw dist_S) M s6a_rom) (mkst R1 (zw dist_B) M1 s6a_rom)
        /\ ib_mframe v M M1 /\ agree_out [(NF + 32, 8)] M M1
        /\ IBMEM v (bset_w b w1) I0 M1 /\ IBFIXL v R1 /\ IBVARS3S w1 R1
        /\ getr R1 19 = zw ((S + 128) / 2 ^ 3 + 2147450880) /\ getr R1 26 = zw ((S + 140) / 2 ^ 3 + 2147450880)
        /\ getr R1 10 = zw (ib_codeptr v (is_distcode (w_s (b_w b)))
                            + 4 * BITSv (ir_hold (w_r w1)) (is_distbits (w_s (b_w b))))
        /\ getr R1 24 = zw (code_bits h1) /\ getr R1 20 = getr R 20
        /\ cell s6a_segs M1 (FA + 392) 8 (ir_left (w_r w1))
        /\ w_s w1 = w_s (b_w b) /\ w_c w1 = w_c (b_w b)
        /\ ir_put (w_r w1) = ir_put (w_r (b_w b)) /\ ir_left (w_r w1) = ir_left (w_r (b_w b))
        /\ 0 <= ir_hold (w_r w1) < 2 ^ ir_bits (w_r w1) /\ 0 <= ir_bits (w_r w1) < 64
        /\ h1 = cat (is_codes (w_s (b_w b))) (is_distcode (w_s (b_w b)))
                    (BITSv (ir_hold (w_r w1)) (is_distbits (w_s (b_w b))))
        /\ code_bits h1 <= ir_bits (w_r w1)
        /\ (forall j, 0 <= j < ir_have (w_r w1) -> 0 <= arr_get (ic_input (w_c w1)) (ir_next (w_r w1) + j) < 256)
    | ALeave w1 => exists R1 M1,
        mstepsF s6a_segs RNG (mkst R (zw dist_S) M s6a_rom) (mkst R1 (zw AddrA.f_ib_in) M1 s6a_rom)
        /\ ib_mframe v M M1 /\ agree_out [(NF + 32, 8)] M M1 /\ IBMEM v (bset_w b w1) I0 M1 /\ IBFIXL v R1
        /\ ir_have (w_r w1) = 0 /\ cell s6a_segs M1 (FA + 392) 8 (ir_left (w_r w1))
        /\ getr R1 10 = zw CP /\ getr R1 11 = zw (NF + 32) /\ getr R1 1 = zw ds_R
    | ARet _ _ => False
    end.
  Proof using C FP.
    intros b I0 R M ext HM HF HV G24 Hm C400 T Hext Hcofs Hh Hb Hin.
    pose proof (bx_sp v C) as (Csp1 & Csp2 & Csp3 & Csp4). pose proof (bx_S v C) as (CS1 & CS2 & CS3).
    pose proof (bx_NF v C) as (CNF1 & CNF2 & CNF3). pose proof (bx_CP v C) as (CC1 & CC2 & CC3).
    pose proof (bx_am v C) as (Am_C & Am_F & Am_N & Am_Z & Am_S & _).
    pose proof (fa_of_bounds (bc_sp v)) as (Fa1 & Fa2).
    unfold IB_SAVE, IB_NFR in *.
    assert (S47 : S + 7176 <= 2 ^ 47) by (clear - Am_S; unfold amem_rng, SHB, HIGHMEM_LO in Am_S; lia).
    pose proof HF as (F2 & F8 & F9 & F23 & F24 & F3 & F4).
    pose proof HV as (V26 & V18 & V21).
    pose proof (bm_fr _ _ _ _ HM) as Hfr.
    pose proof (bm_sh _ _ _ _ HM) as (_ & _ & ZS & _).
    destruct (bm_tabs _ _ _ _ HM Hm) as (_ & C112S & _ & C124 & _).
    destruct (iba_tab_cells v C _ M _ (bm_rod _ _ _ _ HM) (bm_arrs _ _ _ _ HM) Hcofs) as (TAB & TABr & TA0 & TAn).
    pose proof (tab1_facts DISTS _ _ ext (ir_hold (w_r (b_w b))) T ltac:(lia)) as (Ix & Rlb & Bcb & _).
    cbv zeta in Ix, Bcb.
    destruct (iba_tab_sh v C RNG M _ FP (bm_sh _ _ _ _ HM) Hcofs ltac:(lia)) as (AmA & ZA & RA & RAsh).
    assert (Hh64 : 0 <= ir_hold (w_r (b_w b)) < 2 ^ 64)
      by (assert (2 ^ ir_bits (w_r (b_w b)) <= 2 ^ 64) by (apply Z.pow_le_mono_r; lia); lia).
    change (DECODE1 (is_distcode (w_s (b_w b))) (is_distbits (w_s (b_w b))) (b_w b))
      with (DECODE_k 8 (is_distcode (w_s (b_w b))) (fun h => BITSv h (is_distbits (w_s (b_w b)))) code_bits (b_w b)).
    destruct (Z_le_gt_dec (code_bits (cat (is_codes (w_s (b_w b))) (is_distcode (w_s (b_w b)))
                                 (BITSv (ir_hold (w_r (b_w b))) (is_distbits (w_s (b_w b))))))
                          (ir_bits (w_r (b_w b)))) as [Hit|Miss].
    - rewrite decode_k_hit by (rewrite code_at_cat; exact Hit). rewrite code_at_cat.
      destruct (ds_entry M R FA S (ib_codeptr v (is_distcode (w_s (b_w b)))) (cext (is_distcode (w_s (b_w b))))
                  (ir_hold (w_r (b_w b))) (ir_bits (w_r (b_w b))) (is_distbits (w_s (b_w b)))
                  (cat (is_codes (w_s (b_w b))) (is_distcode (w_s (b_w b)))) RNG
                  F9 V26 V18 F24 G24 ltac:(lia) ltac:(lia) TA0 TAn Hh64 Hb ltac:(lia) ltac:(lia) Am_S AmA ZS ZA
                  ltac:(fsl Hfr) C112S C124 TAB
                  (fp_frame472 v RNG FP C) (fp_S v RNG FP) (fp_shS v RNG FP C) RA RAsh true Hit)
        as (R1 & MS & R1_10 & R1_19 & R1_22 & R1_25 & _ & R1_20 & FR1).
      exists R1, M. split; [exact MS|].
      split; [apply ib_mframe_refl|]. split; [apply agree_out_refl|].
      split; [destruct b; exact HM|].
      split; [unfold IBFIXL; rewrite !FR1 by reflexivity; exact HF|].
      split; [unfold IBVARS3S; rewrite !FR1 by reflexivity; exact HV|].
      split; [exact R1_22|]. split; [exact R1_25|]. split; [exact R1_10|]. split; [exact R1_19|].
      split; [apply FR1; reflexivity|]. split; [exact C400|].
      split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
      split; [exact Hh|]. split; [exact Hb|]. split; [reflexivity|]. split; [exact Hit | exact Hin].
    - apply Z.gt_lt in Miss.
      destruct (ds_entry M R FA S (ib_codeptr v (is_distcode (w_s (b_w b)))) (cext (is_distcode (w_s (b_w b))))
                  (ir_hold (w_r (b_w b))) (ir_bits (w_r (b_w b))) (is_distbits (w_s (b_w b)))
                  (cat (is_codes (w_s (b_w b))) (is_distcode (w_s (b_w b)))) RNG
                  F9 V26 V18 F24 G24 ltac:(lia) ltac:(lia) TA0 TAn Hh64 Hb ltac:(lia) ltac:(lia) Am_S AmA ZS ZA
                  ltac:(fsl Hfr) C112S C124 TAB
                  (fp_frame472 v RNG FP C) (fp_S v RNG FP) (fp_shS v RNG FP C) RA RAsh false Miss)
        as (R2 & MS2 & R2_10 & R2_19 & R2_22 & R2_25 & R2_20 & _ & FR2).
      assert (HF2 : IBFIXL v R2)
        by (unfold IBFIXL; rewrite !FR2 by reflexivity; exact HF).
      assert (HV2 : IBVARS3S (b_w b) R2)
        by (unfold IBVARS3S; rewrite !FR2 by reflexivity; exact HV).
      pose proof (ds_loop1 v C RNG FP 7 b I0 R2 M ext HM HF2 HV2 R2_22 R2_25 (R2_20 eq_refl) C400 Hm T
                    Hext Hcofs Hh Hb Hin ltac:(change (Z.of_nat (Datatypes.S 7)) with 8; lia) Miss) as LP.
      destruct (DECODE_k 8 (is_distcode (w_s (b_w b))) (fun h => BITSv h (is_distbits (w_s (b_w b)))) code_bits (b_w b))
        as [h1 w1 | w1 | rc w1]; [| | exact LP].
      + destruct LP as (R3 & M3 & MS3 & MF3 & AO3 & HM3 & HF3 & HV3 & Q22 & Q25 & Q10 & Q19 & Q20 & QS & Q400 & Es & Ec & Ep
                        & El & Hh3 & Hb3 & Eh1 & Hcb1 & Hin1).
        exists R3, M3.
        split; [exact (mstepsF_trans s6a_segs RNG _ _ _ MS2 MS3)|].
        split; [exact MF3|]. split; [exact AO3|]. split; [exact HM3|].
        split; [exact HF3|].
        split; [exact HV3|]. split; [exact Q22|]. split; [exact Q25|]. split; [exact Q10|]. split; [exact Q19|].
        split; [rewrite QS; apply FR2; reflexivity|]. split; [exact Q400|].
        split; [exact Es|]. split; [exact Ec|]. split; [exact Ep|]. split; [exact El|]. split; [exact Hh3|].
        split; [exact Hb3|]. split; [exact Eh1|]. split; [exact Hcb1 | exact Hin1].
      + destruct LP as (R3 & M3 & MS3 & MF3 & AO3 & HM3 & HF3 & Hz3 & Q400 & Q10 & Q11 & Q1).
        exists R3, M3.
        split; [exact (mstepsF_trans s6a_segs RNG _ _ _ MS2 MS3)|].
        split; [exact MF3|]. split; [exact AO3|]. split; [exact HM3|]. split; [exact HF3|]. split; [exact Hz3|].
        split; [exact Q400|]. split; [exact Q10|]. split; [exact Q11 | exact Q1].
  Qed.
End First.
End FXG.
