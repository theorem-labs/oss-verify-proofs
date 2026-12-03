(* ZIB_A, arm group LEN (g-residue,           ): LEN's slow symbol over the walk's relation on the dsl ASan image (the
   twin of                  ), first part: ls_first, from LEN's entry (have < 6 or left < 258; IbA_LenSym1a.ls_slow)
   through the first level: the entry (ls_entry_hit / ls_entry_miss: s9 parked in frame 176, IbFscr6a.ibmem_f176) and,
   on a miss, the loop (IbA_LenSym3a.ls_loop1), to here (ls_B) or to in()'s entry. *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbCtx6a IbLib6a IbMem6a IbIn6a IbFp6a IbA_Sto6a IbFscr6a IbA_LenTaba IbA_LenFast2a IbA_LenSym1a IbA_LenSym1c IbA_LenSym3a IbA_TabFa.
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

Local Ltac fsl Hfr :=
  apply (ib_fslot _ _); [exact Hfr | unfold ib_fslots; cbn [In]; repeat (first [left; reflexivity | right])].

(* zlib 1.4 (unit-d           ): LEN's entry is IbArmL6a's (s4 = (S + 108) >> 3, s10 = in()); its slow path spills
   s4 to the frame temp FA + 240 (IbA_LenSym1a.ls_slow; IbA_TabFa.ibmem_ftmp) and put to its spill slot FA + 296
   (ls_entry_*; IbMem6a.ibmem_put). From the slow entry on a2 is a temporary and s6 is the bit count, so the post is
   IBFIXL / IBVARS3S with put in frame 296; both spill cells are stated (the tail + 0x1908 reads frame 240). *)
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.
Section First.
  Variable v : ibcv.
  Hypothesis C : ibctx v.
  Variable RNG : footprint.
  Hypothesis FP : IBFP v RNG.
  Local Abbreviation S := (bc_S v). Local Abbreviation FA := (fa_of (bc_sp v)).
  Local Abbreviation NF := (bc_NF v). Local Abbreviation CP := (bc_CP v).

  Lemma ls_first : forall (b : ibst) (I0 : Z) (R : bvmap 5 word) (M : word -> option byte) (ext : Z),
    IBMEM v b I0 M -> IBFIX v R ->
    (getr R 20 = zw (Z.shiftr (S + 108) 3) /\ getr R 26 = zw AddrA.f_ib_in) -> IBVARS v (b_w b) R ->
    is_mode (w_s (b_w b)) = LEN ->
    cell s6a_segs M (FA + 392) 8 (ir_left (w_r (b_w b))) ->
    (ir_have (w_r (b_w b)) < 6 \/ ir_left (w_r (b_w b)) < 258) -> 0 <= ir_left (w_r (b_w b)) < 2 ^ 31 ->
    tab_ok LENS (cat (is_codes (w_s (b_w b))) (is_lencode (w_s (b_w b)))) (is_lenbits (w_s (b_w b))) ext = true ->
    ext <= cext (is_lencode (w_s (b_w b))) -> ib_cofs (is_lencode (w_s (b_w b))) ->
    0 <= ir_hold (w_r (b_w b)) < 2 ^ ir_bits (w_r (b_w b)) -> 0 <= ir_bits (w_r (b_w b)) < 64 ->
    (forall j, 0 <= j < ir_have (w_r (b_w b)) ->
               0 <= arr_get (ic_input (w_c (b_w b))) (ir_next (w_r (b_w b)) + j) < 256) ->
    0 <= ir_put (w_r (b_w b)) <= bc_WN v ->
    match DECODE1 (is_lencode (w_s (b_w b))) (is_lenbits (w_s (b_w b))) (b_w b) with
    | ARun h1 w1 => exists R1 M1,
        mstepsF s6a_segs RNG (mkst R (zw (pcb_arm LEN)) M s6a_rom) (mkst R1 (zw ls_B) M1 s6a_rom)
        /\ ib_mframe v M M1 /\ agree_out [(FA + 240, 8); (FA + 296, 8); (NF + 32, 8)] M M1
        /\ IBMEM v (bset_w b w1) I0 M1 /\ IBFIXL v R1 /\ IBVARS3S w1 R1
        /\ getr R1 19 = zw ((S + 120) / 2 ^ 3 + 2147450880) /\ getr R1 26 = zw ((S + 136) / 2 ^ 3 + 2147450880)
        /\ getr R1 10 = zw (ib_codeptr v (is_lencode (w_s (b_w b)))
                            + 4 * BITSv (ir_hold (w_r w1)) (is_lenbits (w_s (b_w b))))
        /\ getr R1 24 = zw (code_bits h1)
        /\ cell s6a_segs M1 (FA + 240) 8 (Z.shiftr (S + 108) 3)
        /\ cell s6a_segs M1 (FA + 296) 8 (bc_W v + ir_put (w_r w1))
        /\ cell s6a_segs M1 (FA + 392) 8 (ir_left (w_r w1))
        /\ w_s w1 = w_s (b_w b) /\ w_c w1 = w_c (b_w b)
        /\ ir_put (w_r w1) = ir_put (w_r (b_w b)) /\ ir_left (w_r w1) = ir_left (w_r (b_w b))
        /\ 0 <= ir_hold (w_r w1) < 2 ^ ir_bits (w_r w1) /\ 0 <= ir_bits (w_r w1) < 64
        /\ h1 = cat (is_codes (w_s (b_w b))) (is_lencode (w_s (b_w b)))
                    (BITSv (ir_hold (w_r w1)) (is_lenbits (w_s (b_w b))))
        /\ code_bits h1 <= ir_bits (w_r w1)
        /\ (forall j, 0 <= j < ir_have (w_r w1) -> 0 <= arr_get (ic_input (w_c w1)) (ir_next (w_r w1) + j) < 256)
    | ALeave w1 => exists R1 M1,
        mstepsF s6a_segs RNG (mkst R (zw (pcb_arm LEN)) M s6a_rom) (mkst R1 (zw AddrA.f_ib_in) M1 s6a_rom)
        /\ ib_mframe v M M1 /\ agree_out [(FA + 240, 8); (FA + 296, 8); (NF + 32, 8)] M M1
        /\ IBMEM v (bset_w b w1) I0 M1 /\ IBFIXL v R1
        /\ ir_have (w_r w1) = 0 /\ cell s6a_segs M1 (FA + 392) 8 (ir_left (w_r w1))
        /\ cell s6a_segs M1 (FA + 240) 8 (Z.shiftr (S + 108) 3)
        (* put as it was at LEN's entry (the loop's ALeave post does not name w1's put) *)
        /\ cell s6a_segs M1 (FA + 296) 8 (bc_W v + ir_put (w_r (b_w b)))
        /\ getr R1 10 = zw CP /\ getr R1 11 = zw (NF + 32) /\ getr R1 1 = zw ls_R
    | ARet _ _ => False
    end.
  Proof using C FP.
    intros b I0 R M ext HM HF (H20 & H26) HV Hm C400 Hslow Hlf T Hext Hcofs Hh Hb Hin Hput.
    pose proof (bx_sp v C) as (Csp1 & Csp2 & Csp3 & Csp4). pose proof (bx_S v C) as (CS1 & CS2 & CS3).
    pose proof (bx_NF v C) as (CNF1 & CNF2 & CNF3). pose proof (bx_CP v C) as (CC1 & CC2 & CC3).
    pose proof (bx_W v C) as (CW1 & CW2 & CW3).
    pose proof (bx_am v C) as (Am_C & Am_F & Am_N & Am_Z & Am_S & _).
    pose proof (fa_of_bounds (bc_sp v)) as (Fa1 & Fa2).
    pose proof (bx_d_fN v C) as DfN.
    unfold IB_SAVE, IB_NFR in *.
    assert (S47 : S + 7176 <= 2 ^ 47) by (clear - Am_S; unfold amem_rng, SHB, HIGHMEM_LO in Am_S; lia).
    assert (AmF : amem_rng FA 472) by (clear - Am_F Fa1 Fa2; unfold amem_rng in *; lia).
    assert (DSF : S + 7176 <= FA \/ FA + 472 <= S)
      by (assert (P : forall x, S <= x < S + 7176 -> ~ (FA <= x < FA + (bc_sp v - FA)))
            by (intros x Hx; pose proof (proj1 (proj2 (bx_d_sS v C x Hx))) as H; lia);
          pose proof (ptw_iv S 7176 FA (bc_sp v - FA) ltac:(lia) ltac:(lia) P); lia).
    pose proof HF as (F2 & F8 & F9 & F23 & F25 & F3 & F4 & F22).
    pose proof HV as (V27 & V18 & V21 & V12).
    assert (Hhv : 0 <= ir_have (w_r (b_w b)) < 2 ^ 31)
      by (pose proof (bm_inrng _ _ _ _ HM) as (Hv0 & Hv1); pose proof (bx_INP v C) as (CI1 & CI2 & CI3);
          pose proof (bx_NIN v C) as (CN1 & CN2 & CN3 & CN4); lia).
    assert (Hh64 : 0 <= ir_hold (w_r (b_w b)) < 2 ^ 64)
      by (assert (2 ^ ir_bits (w_r (b_w b)) <= 2 ^ 64) by (apply Z.pow_le_mono_r; lia); lia).
    assert (HS4 : 0 <= Z.shiftr (S + 108) 3 < 2 ^ 64)
      by (rewrite Z.shiftr_div_pow2 by lia; split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]).
    (* LEN's entry: the s4 spill, the slow path *)
    destruct (ls_slow RNG M R FA (ir_have (w_r (b_w b))) (ir_left (w_r (b_w b))) (Z.shiftr (S + 108) 3) F9 V21 H20
                ltac:(lia) Hhv Hlf HS4 Hslow C400 ltac:(intros x Hx; apply (bm_map_f _ _ _ _ HM); lia)
                (fp_frame472 v RNG FP C))
      as (R0 & MS0 & FR0).
    set (M0 := wbytes M (zw (FA + 240)) (Z_to_le_bytes 8 (Z.shiftr (S + 108) 3))) in MS0.
    assert (HM0 : IBMEM v b I0 M0)
      by exact (ibmem_ftmp v C b I0 M 240 (Z_to_le_bytes 8 (Z.shiftr (S + 108) 3)) HM ltac:(lia)
                  ltac:(rewrite length_Z_to_le_bytes; lia) ltac:(left; rewrite length_Z_to_le_bytes; lia) ltac:(tb_nfs)).
    (* the slow entry's put spill *)
    set (PUT := bc_W v + ir_put (w_r (b_w b))).
    set (M1 := wbytes M0 (zw (FA + 296)) (Z_to_le_bytes 8 PUT)).
    assert (HM1 : IBMEM v b I0 M1).
    { pose proof (ibmem_put v b I0 M0 (ir_put (w_r (b_w b))) C HM0 ltac:(lia)) as H. rewrite bput_id in H. exact H. }
    assert (AO01 : agree_out [(FA + 240, 8); (FA + 296, 8)] M M1).
    { unfold M1, M0. apply agree_out_wbytes; [apply agree_out_wbytes; [apply agree_out_refl | lia | | ] | lia | |].
      all: try (rewrite length_Z_to_le_bytes; lia).
      all: intros x Hx; rewrite length_Z_to_le_bytes in Hx; cbn [in_franges]; lia. }
    assert (MF1 : ib_mframe v M M1).
    { split; [intros x Hx; unfold M1, M0; repeat apply wbytes_grows; exact Hx|].
      intros x X1 _ _ _ _ _ _ _. apply AO01. intros Hin'. cbn [in_franges] in Hin'. apply X1. lia. }
    assert (C392a : cell s6a_segs M1 (FA + 392) 8 (ir_left (w_r (b_w b))))
      by (unfold M1, M0; apply cell_write_other; [apply cell_write_other; [exact C400 | ..] | ..];
          rewrite ?length_Z_to_le_bytes; lia).
    assert (C240a : cell s6a_segs M1 (FA + 240) 8 (Z.shiftr (S + 108) 3))
      by (unfold M1, M0; apply cell_write_other; [apply cell_write_same; lia | ..]; rewrite ?length_Z_to_le_bytes; lia).
    assert (C296a : cell s6a_segs M1 (FA + 296) 8 PUT) by (unfold M1; apply cell_write_same; lia).
    (* the tables and frame cells, from IBMEM at M0 *)
    pose proof (bm_fr _ _ _ _ HM0) as Hfr.
    pose proof (bm_sh _ _ _ _ HM0) as (_ & _ & ZS & _).
    destruct (bm_tabs _ _ _ _ HM0 Hm) as (C104 & _ & C120 & _ & _).
    destruct (iba_tab_cells v C _ M0 _ (bm_rod _ _ _ _ HM0) (bm_arrs _ _ _ _ HM0) Hcofs) as (TAB & TABr & TA0 & TAn).
    pose proof (tab1_facts LENS _ _ ext (ir_hold (w_r (b_w b))) T ltac:(lia)) as (Ix & Rlb & Bcb & _).
    cbv zeta in Ix, Bcb.
    destruct (iba_tab_sh v C RNG M0 _ FP (bm_sh _ _ _ _ HM0) Hcofs ltac:(lia)) as (AmA & ZA & RA & RAsh).
    assert (DAF : ib_codeptr v (is_lencode (w_s (b_w b))) + 4 * cext (is_lencode (w_s (b_w b))) <= FA
                  \/ FA + 472 <= ib_codeptr v (is_lencode (w_s (b_w b))))
      by (clear - DSF Hcofs CS1 Fa1 Csp1; destruct (is_lencode (w_s (b_w b))) as [o| |];
          cbn [ib_codeptr cext ib_cofs] in *; unfold IB_LENFIX, IB_DISTFIX in *; lia).
    assert (W296 : forall x : word, FA + 296 <= bv_unsigned x < FA + 304 -> M0 x <> None)
      by (intros x Hx; apply (bm_map_f _ _ _ _ HM0); lia).
    assert (H12' : getr R0 12 = zw PUT) by (rewrite FR0 by reflexivity; exact V12).
    change (DECODE1 (is_lencode (w_s (b_w b))) (is_lenbits (w_s (b_w b))) (b_w b))
      with (DECODE_k 8 (is_lencode (w_s (b_w b))) (fun h => BITSv h (is_lenbits (w_s (b_w b)))) code_bits (b_w b)).
    destruct (Z_le_gt_dec (code_bits (cat (is_codes (w_s (b_w b))) (is_lencode (w_s (b_w b)))
                                 (BITSv (ir_hold (w_r (b_w b))) (is_lenbits (w_s (b_w b))))))
                          (ir_bits (w_r (b_w b)))) as [Hit|Miss].
    - rewrite decode_k_hit by (rewrite code_at_cat; exact Hit). rewrite code_at_cat.
      destruct (ls_entry_hit M0 R0 FA S (ib_codeptr v (is_lencode (w_s (b_w b)))) (cext (is_lencode (w_s (b_w b))))
                  (ir_hold (w_r (b_w b))) (ir_bits (w_r (b_w b))) (is_lenbits (w_s (b_w b))) PUT
                  (cat (is_codes (w_s (b_w b))) (is_lencode (w_s (b_w b)))) RNG
                  ltac:(rewrite FR0 by reflexivity; exact F9) ltac:(rewrite FR0 by reflexivity; exact V27)
                  ltac:(rewrite FR0 by reflexivity; exact V18) ltac:(rewrite FR0 by reflexivity; exact F25)
                  H12' ltac:(lia)
                  ltac:(lia) ltac:(lia) TA0 TAn Hh64 Hb ltac:(lia) ltac:(lia) DSF DAF AmF Am_S AmA ZS ZA
                  ltac:(fsl Hfr) ltac:(fsl Hfr) C104 C120 TAB W296
                  (fp_frame472 v RNG FP C) (fp_S v RNG FP) (fp_shS v RNG FP C) RA RAsh Hit)
        as (R1 & MS & R1_10 & R1_24 & R1_19 & R1_26 & FR1).
      exists R1, M1. split; [exact (mstepsF_trans s6a_segs RNG _ _ _ MS0 MS)|].
      split; [exact MF1|].
      split; [eapply agree_out_weaken; [exact AO01 | intros x Hx; cbn [in_franges] in *; tauto]|].
      split; [destruct b; exact HM1|].
      split; [unfold IBFIXL; rewrite !FR1 by reflexivity; rewrite !FR0 by reflexivity; repeat split; assumption|].
      split; [unfold IBVARS3S; rewrite !FR1 by reflexivity; rewrite !FR0 by reflexivity;
              split; [exact V27|]; split; [exact V18 | exact V21]|].
      split; [exact R1_19|]. split; [exact R1_26|]. split; [exact R1_10|]. split; [exact R1_24|].
      split; [exact C240a|]. split; [exact C296a|]. split; [exact C392a|].
      split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
      split; [exact Hh|]. split; [exact Hb|]. split; [reflexivity|]. split; [exact Hit | exact Hin].
    - apply Z.gt_lt in Miss.
      destruct (ls_entry_miss M0 R0 FA S (ib_codeptr v (is_lencode (w_s (b_w b)))) (cext (is_lencode (w_s (b_w b))))
                  (ir_hold (w_r (b_w b))) (ir_bits (w_r (b_w b))) (is_lenbits (w_s (b_w b))) PUT
                  (cat (is_codes (w_s (b_w b))) (is_lencode (w_s (b_w b)))) RNG
                  ltac:(rewrite FR0 by reflexivity; exact F9) ltac:(rewrite FR0 by reflexivity; exact V27)
                  ltac:(rewrite FR0 by reflexivity; exact V18) ltac:(rewrite FR0 by reflexivity; exact F25)
                  H12' ltac:(lia)
                  ltac:(lia) ltac:(lia) TA0 TAn Hh64 Hb ltac:(lia) ltac:(lia) DSF DAF AmF Am_S AmA ZS ZA
                  ltac:(fsl Hfr) ltac:(fsl Hfr) C104 C120 TAB W296
                  (fp_frame472 v RNG FP C) (fp_S v RNG FP) (fp_shS v RNG FP C) RA RAsh Miss)
        as (R2 & MS2 & R2_10 & R2_24 & R2_19 & R2_26 & R2_22 & FR2).
      assert (HF2 : IBFIXL v R2)
        by (unfold IBFIXL; rewrite !FR2 by reflexivity; rewrite !FR0 by reflexivity; repeat split; assumption).
      assert (HV2 : IBVARS3S (b_w b) R2)
        by (unfold IBVARS3S; rewrite !FR2 by reflexivity; rewrite !FR0 by reflexivity;
            split; [exact V27|]; split; [exact V18 | exact V21]).
      pose proof (ls_loop1 v C RNG FP 7 b I0 R2 M1 ext HM1 HF2 HV2 R2_19 R2_26 R2_22 C392a Hm T
                    Hext Hcofs Hh Hb Hin ltac:(change (Z.of_nat (Datatypes.S 7)) with 8; lia) Miss) as LP.
      destruct (DECODE_k 8 (is_lencode (w_s (b_w b))) (fun h => BITSv h (is_lenbits (w_s (b_w b)))) code_bits (b_w b))
        as [h1 w1 | w1 | rc w1]; [| | exact LP].
      + destruct LP as (R3 & M3 & MS3 & MF3 & AO3 & HM3 & HF3 & HV3 & Q19 & Q26 & Q10 & Q24 & Q22 & Q392 & Es & Ec & Ep
                        & El & Hh3 & Hb3 & Eh1 & Hcb1 & Hin1).
        exists R3, M3.
        split; [exact (mstepsF_trans s6a_segs RNG _ _ _ MS0 (mstepsF_trans s6a_segs RNG _ _ _ MS2 MS3))|].
        split; [exact (ib_mframe_trans v _ _ _ MF1 MF3)|].
        split; [intros x Hx; cbn [in_franges] in Hx; rewrite (AO3 x ltac:(cbn [in_franges]; tauto));
                exact (AO01 x ltac:(cbn [in_franges]; tauto))|].
        split; [exact HM3|]. split; [exact HF3|]. split; [exact HV3|].
        split; [exact Q19|]. split; [exact Q26|]. split; [exact Q10|]. split; [exact Q24|].
        split; [eapply cell_agree_out; [exact AO3 | intros y Hy Hin'; cbn [in_franges] in Hin'; cbn in Hy; lia
                                       | lia | cbn; lia | exact C240a]|].
        split; [rewrite Ep; eapply cell_agree_out; [exact AO3 | intros y Hy Hin'; cbn [in_franges] in Hin'; cbn in Hy; lia
                                                   | lia | cbn; lia | exact C296a]|].
        split; [exact Q392|].
        split; [exact Es|]. split; [exact Ec|]. split; [exact Ep|]. split; [exact El|]. split; [exact Hh3|].
        split; [exact Hb3|]. split; [exact Eh1|]. split; [exact Hcb1 | exact Hin1].
      + destruct LP as (R3 & M3 & MS3 & MF3 & AO3 & HM3 & HF3 & Hz3 & Q392 & Q10 & Q11 & Q1).
        exists R3, M3.
        split; [exact (mstepsF_trans s6a_segs RNG _ _ _ MS0 (mstepsF_trans s6a_segs RNG _ _ _ MS2 MS3))|].
        split; [exact (ib_mframe_trans v _ _ _ MF1 MF3)|].
        split; [intros x Hx; cbn [in_franges] in Hx; rewrite (AO3 x ltac:(cbn [in_franges]; tauto));
                exact (AO01 x ltac:(cbn [in_franges]; tauto))|].
        split; [exact HM3|]. split; [exact HF3|]. split; [exact Hz3|]. split; [exact Q392|].
        split; [eapply cell_agree_out; [exact AO3 | intros y Hy Hin'; cbn [in_franges] in Hin'; cbn in Hy; lia
                                       | lia | cbn; lia | exact C240a]|].
        split; [eapply cell_agree_out; [exact AO3 | intros y Hy Hin'; cbn [in_franges] in Hin'; cbn in Hy; lia
                                       | lia | cbn; lia | exact C296a]|].
        split; [exact Q10|]. split; [exact Q11 | exact Q1].
  Qed.
End First.
End FXG.
