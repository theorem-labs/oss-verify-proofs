(*         (ZIB_P,           ): the P twin of           's                  LEN's slow symbol, whole: from LEN's
   entry (have < 6 or left < 258), the model's back_lsym_am against the machine. A symbol ends at ls_E (+0xad8:
   state->length = here.val, s0 = here.val, a1 = here.op, s8 = here.bits, so IBFIXL there); a dry input ends at
   inf_leave, in() having nothing left to give (IbIn6p's ib_in_null_at / ib_in_null_at_s1, J6BP r2). The first
   level is the entry (IbA_LenSym1p) and, on a miss, ls_loop1 (IbA_LenSym3p); a link then spills strm, and is a
   hit (IbA_LenSym2p) or ls_loop2 (IbA_LenSym4p), ending with ls_end2. NEW. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require DPImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState InflateArms InfBack InflateGarbBase
  InflateInv InflateInvTab.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P Require Import Segs6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S Require Import InflMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflRod6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require ZArmsGen.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6BP Require Import IbCtx6p IbLib6p IbPull6p IbMem6p IbIn6p IbRomL6p IbA_LenSym0p
  IbA_LenSym1p IbA_LenSym2p IbA_LenTabp IbA_LenSym3p IbA_LenSym4p.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Lemma term_ok_mono : forall ty m m' e, m <= m' -> term_ok ty m e = true -> term_ok ty m' e = true.
Proof.
  intros ty m m' e Hm H. unfold term_ok in *. cbv zeta in *.
  apply andb_prop in H as [H K]. apply andb_prop in H as [H1 H2]. apply Z.leb_le in H2.
  rewrite H1, K. replace (code_bits e <=? m') with true by (symmetry; apply Z.leb_le; lia). reflexivity.
Qed.

Lemma lsym_islink_iff : forall h, lsym_islink h = true <-> 1 <= code_op h <= 15.
Proof.
  intros h. pose proof (code_op_range h) as Rop. unfold lsym_islink. split.
  - intros E. apply andb_prop in E as [E1 E2]. apply negb_true_iff, Z.eqb_neq in E1. apply Z.eqb_eq in E2.
    pose proof (link_op_lt16 h E2). lia.
  - intros Hop. assert (Hc : code_op h = 1 \/ code_op h = 2 \/ code_op h = 3 \/ code_op h = 4 \/ code_op h = 5
                             \/ code_op h = 6 \/ code_op h = 7 \/ code_op h = 8 \/ code_op h = 9 \/ code_op h = 10
                             \/ code_op h = 11 \/ code_op h = 12 \/ code_op h = 13 \/ code_op h = 14 \/ code_op h = 15)
      by lia.
    repeat (destruct Hc as [E|Hc]; [rewrite E; reflexivity|]). rewrite Hc. reflexivity.
Qed.

Lemma drop_lt : forall h b n, 0 <= h < 2 ^ b -> 0 <= n <= b -> 0 <= h / 2 ^ n < 2 ^ (b - n).
Proof.
  intros h b n Hh Hn. assert (P : 0 < 2 ^ n) by (apply Z.pow_pos_nonneg; lia).
  split; [apply Z.div_pos; lia|]. apply Z.div_lt_upper_bound; [lia|].
  rewrite <- Z.pow_add_r by lia. replace (n + (b - n)) with b by lia. lia.
Qed.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.
Section Sym.
  Variable v : ibcv.
  Hypothesis C : ibctx v.

  (* in()'s refusals at the two levels, with the frame IbIn6p asks *)
  Local Lemma ls_ret_fail' : forall (M0 : word -> option byte) (R0 : bvmap 5 word), getr R0 10 = zw 0 ->
    exists R0', msteps DPImg.psegs (mkst R0 (zw ls_R) M0 s6p_rom)
                  (mkst R0' (zw (addr! (AddrP.f_inflateBack + 0xe94))) M0 s6p_rom)
                /\ (forall q, reg_in q [21]%bv = false -> getr R0' q = getr R0 q).
  Proof. intros M0 R0 H. destruct (ls_ret_fail M0 R0 H) as (R0' & MS & FR). exists R0'. split; [exact MS | intros q _; apply FR]. Qed.
  Local Lemma ls_ret2_fail' : forall (M0 : word -> option byte) (R0 : bvmap 5 word), getr R0 10 = zw 0 ->
    exists R0', msteps DPImg.psegs (mkst R0 (zw ls_R2) M0 s6p_rom)
                  (mkst R0' (zw (addr! (AddrP.f_inflateBack + 0xf20))) M0 s6p_rom)
                /\ (forall q, reg_in q [21]%bv = false -> getr R0' q = getr R0 q).
  Proof. intros M0 R0 H. destruct (ls_ret2_fail M0 R0 H) as (R0' & MS & FR). exists R0'. split; [exact MS | intros q _; apply FR]. Qed.

  Lemma ls_sym : forall (b : ibst) (I0 : Z) (R : bvmap 5 word) (M : word -> option byte) (ext : Z),
    IBMEM v b I0 M -> IBFIX v R -> IBVARS v (b_w b) R -> is_mode (w_s (b_w b)) = LEN ->
    (ir_have (w_r (b_w b)) < 6 \/ ir_left (w_r (b_w b)) < 258) ->
    tab_ok LENS (cat (is_codes (w_s (b_w b))) (is_lencode (w_s (b_w b)))) (is_lenbits (w_s (b_w b))) ext = true ->
    ext <= cext (is_lencode (w_s (b_w b))) -> ib_cofs (is_lencode (w_s (b_w b))) ->
    0 <= ir_hold (w_r (b_w b)) < 2 ^ ir_bits (w_r (b_w b)) -> 0 <= ir_bits (w_r (b_w b)) < 64 ->
    0 <= ir_left (w_r (b_w b)) < 2 ^ 31 ->
    (forall j, 0 <= j < ir_have (w_r (b_w b)) ->
               0 <= arr_get (ic_input (w_c (b_w b))) (ir_next (w_r (b_w b)) + j) < 256) ->
    snd (ZArmsGen.ib_in (b_i b)) = [] -> zlength (snd (b_i b)) < 2 ^ 31 ->
    match back_lsym_am (b_w b) with
    | ARun here w1 => exists R1 M1,
        msteps DPImg.psegs (mkst R (zw (pcb_arm LEN)) M s6p_rom) (mkst R1 (zw ls_E) M1 s6p_rom)
        /\ ib_mframe v M M1 /\ IBMEM v (bset_w b w1) I0 M1 /\ IBFIXL v R1 /\ IBVARS v w1 R1
        (* zlib 1.4 (                 , STATEMENT EDIT): here.bits is in s9 (x25; 1.3.1 s8); in()'s descriptor is
           not in a register at 1.4 (1.3.1: s9), that conjunct is gone *)
        /\ getr R1 8 = zw (code_val here) /\ getr R1 11 = zw (code_op here) /\ getr R1 25 = zw (code_bits here)
        /\ cell DPImg.psegs M1 (bc_S v + 108) 4 (code_val here)
        /\ w_s w1 = iset_length (w_s (b_w b)) (code_val here) /\ w_c w1 = w_c (b_w b)
        /\ ir_put (w_r w1) = ir_put (w_r (b_w b)) /\ ir_left (w_r w1) = ir_left (w_r (b_w b))
        /\ 0 <= ir_hold (w_r w1) < 2 ^ ir_bits (w_r w1) /\ 0 <= ir_bits (w_r w1) < 64
        /\ (forall j, 0 <= j < ir_have (w_r w1) -> 0 <= arr_get (ic_input (w_c w1)) (ir_next (w_r w1) + j) < 256)
        /\ is_linkop (code_op here) = false /\ term_ok LENS 15 here = true
    | ALeave w1 => exists R1 M1,
        msteps DPImg.psegs (mkst R (zw (pcb_arm LEN)) M s6p_rom) (mkst R1 (zw pcb_leave) M1 s6p_rom)
        /\ ib_mframe v M M1 /\ IBMEM v (mkB (set_ret (null_in w1) Z_BUF_ERROR) (b_i b) (b_o b)) 0 M1 /\ IBFIXL v R1
        /\ IBVARSL v (set_ret (null_in w1) Z_BUF_ERROR) R1
        /\ getr R1 25 = zw (ir_ret (w_r (set_ret (null_in w1) Z_BUF_ERROR)))
        /\ getr R1 8 = zw (if ir_ret (w_r (set_ret (null_in w1) Z_BUF_ERROR)) =? Z_STREAM_END then 1 else 0)
    | ARet _ _ => False
    end.
  Proof.
    intros b I0 R M ext HM HF HV Hm Hslow T Hext Hcofs Hh Hb Hlf Hin Hn Hz.
    pose proof C as C'.
    destruct C' as [Cret Csp CZ CS CC CW DfZ DfS DfC DfW DZS DZC DZW DSC DSW DCW CI DIf DIZ DIS DIC DIW OZ OC OS OW
                    NI DNf DNZ DNS DNC DNW Sb].
    destruct Csp as (Csp1 & Csp2 & Csp3 & Csp4). destruct CS as (CS1 & CS2 & CS3).
    destruct CC as (CC1 & CC2 & CC3). destruct CZ as (CZ1 & CZ2 & CZ3).
    destruct CI as (CI1 & CI2 & CI3). destruct NI as (NI1 & NI2 & NI3 & NI4).
    clear Cret DfZ DfC DfW DZS DZC DZW DSC DSW DCW DIZ DIS DIC DIW OZ OC OS OW DNZ DNS DNC DNW CW Sb DIf DNf.
    assert (Ih : 0 <= AddrP.img_hi) by (apply Z.leb_le; vm_compute; reflexivity).
    pose proof HM as HM'.
    destruct HM' as [Mrod _ _ _ _ _ _ _ _ (Hv0 & Hv1) _ _ _ Mtab Mfr MmF _ MmS _ _ Marr].
    destruct (Mtab Hm) as (T104 & _ & T120 & _ & _).
    destruct Mfr as (_ & F120 & _).
    pose proof HF as (F2 & F26 & F22 & F9 & F23 & F24 & F3 & F4). pose proof HV as (V18 & V21 & V20 & V27 & V19).
    destruct (ib_tab_cells v C _ M _ Mrod Marr Hcofs) as (TAB & TABr & TA0 & TAn).
    pose proof (ib_tab_frame v _ C Hcofs) as TF.
    unfold IB_FRAME in *.
    pose proof (tab1_facts LENS _ _ ext (ir_hold (w_r (b_w b))) T ltac:(lia)) as (Ix & Rlb & Bcb & _).
    cbv zeta in Ix, Bcb.
    assert (Hhv : 0 <= ir_have (w_r (b_w b)) < 2 ^ 31) by (clear - Hv0 Hv1 CI3 NI3; lia).
    assert (Hh64 : 0 <= ir_hold (w_r (b_w b)) < 2 ^ 64)
      by (assert (2 ^ ir_bits (w_r (b_w b)) <= 2 ^ 64) by (apply Z.pow_le_mono_r; lia); lia).
    (* ===== the first level: here, or in()'s entry ===== *)
    assert (L1 : match DECODE1 (is_lencode (w_s (b_w b))) (is_lenbits (w_s (b_w b))) (b_w b) with
                 | ARun h1 w1 => exists R1 M1,
                     msteps DPImg.psegs (mkst R (zw (pcb_arm LEN)) M s6p_rom) (mkst R1 (zw ls_B) M1 s6p_rom)
                     /\ ib_mframe v M M1 /\ IBMEM v (bset_w b w1) I0 M1 /\ IBFIXL v R1 /\ IBVARS v w1 R1
                     /\ getr R1 10 = zw (ib_codeptr v (is_lencode (w_s (b_w b))))
                     /\ getr R1 12 = zw (ib_codeptr v (is_lencode (w_s (b_w b)))
                                         + 4 * BITSv (ir_hold (w_r w1)) (is_lenbits (w_s (b_w b))))
                     /\ getr R1 25 = zw (code_bits h1)
                     /\ w_s w1 = w_s (b_w b) /\ w_c w1 = w_c (b_w b)
                     /\ ir_put (w_r w1) = ir_put (w_r (b_w b)) /\ ir_left (w_r w1) = ir_left (w_r (b_w b))
                     /\ 0 <= ir_hold (w_r w1) < 2 ^ ir_bits (w_r w1) /\ 0 <= ir_bits (w_r w1) < 64
                     /\ h1 = cat (is_codes (w_s (b_w b))) (is_lencode (w_s (b_w b)))
                                 (BITSv (ir_hold (w_r w1)) (is_lenbits (w_s (b_w b))))
                     /\ code_bits h1 <= ir_bits (w_r w1)
                     /\ (forall j, 0 <= j < ir_have (w_r w1) ->
                                   0 <= arr_get (ic_input (w_c w1)) (ir_next (w_r w1) + j) < 256)
                 | ALeave w1 => exists R1 M1,
                     msteps DPImg.psegs (mkst R (zw (pcb_arm LEN)) M s6p_rom) (mkst R1 (zw AddrP.f_ib_in) M1 s6p_rom)
                     /\ ib_mframe v M M1 /\ IBMEM v (bset_w b w1) I0 M1 /\ IBFIXL v R1 /\ ir_have (w_r w1) = 0
                     /\ getr R1 26 = zw (bc_W v + ir_put (w_r w1)) /\ getr R1 20 = zw (ir_left (w_r w1))
                     /\ getr R1 10 = zw (bc_CP v) /\ getr R1 11 = zw (bc_sp v - 240 + 128) /\ getr R1 1 = zw ls_R
                 | ARet _ _ => False
                 end).
    { change (DECODE1 (is_lencode (w_s (b_w b))) (is_lenbits (w_s (b_w b))) (b_w b))
        with (DECODE_k 8 (is_lencode (w_s (b_w b))) (fun h => BITSv h (is_lenbits (w_s (b_w b)))) code_bits (b_w b)).
      destruct (Z_le_gt_dec (code_bits (cat (is_codes (w_s (b_w b))) (is_lencode (w_s (b_w b)))
                                   (BITSv (ir_hold (w_r (b_w b))) (is_lenbits (w_s (b_w b))))))
                            (ir_bits (w_r (b_w b)))) as [Hit|Miss].
      - rewrite decode_k_hit by (rewrite code_at_cat; exact Hit). rewrite code_at_cat.
        destruct (ls_entry_hit M R (bc_sp v - 240) (bc_S v) (bc_CP v) (ib_codeptr v (is_lencode (w_s (b_w b))))
                    (cext (is_lencode (w_s (b_w b)))) (ir_have (w_r (b_w b))) (ir_left (w_r (b_w b)))
                    (ir_bits (w_r (b_w b))) (ir_hold (w_r (b_w b))) (is_lenbits (w_s (b_w b)))
                    (cat (is_codes (w_s (b_w b))) (is_lencode (w_s (b_w b))))
                    F2 F26 V20 V19 V21 V18 ltac:(lia) ltac:(rewrite Zminus_mod, Csp3; reflexivity) CS1 CS2 CS3
                    ltac:(lia) TA0 TAn Hhv Hlf Hb Hh64 ltac:(lia) ltac:(lia) Hslow T120 T104 TAB F120 Hit)
          as (R1 & MS & R1_10 & R1_11 & R1_12 & R1_24 & FR1).
        rewrite ls_A_eq in MS.
        exists R1, M. split; [exact MS|]. split; [apply ib_mframe_refl|].
        split; [destruct b; exact HM|].
        split; [unfold IBFIXL; rewrite !FR1 by reflexivity; exact (IBFIX_L v R HF)|].
        split; [unfold IBVARS; cbv zeta; rewrite !FR1 by reflexivity; exact HV|].
        split; [exact R1_10|]. split; [exact R1_12|]. split; [exact R1_24|].
        split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
        split; [exact Hh|]. split; [exact Hb|]. split; [reflexivity|]. split; [exact Hit | exact Hin].
      - apply Z.gt_lt in Miss.
        destruct (ls_entry_miss M R (bc_sp v - 240) (bc_S v) (bc_CP v) (ib_codeptr v (is_lencode (w_s (b_w b))))
                    (cext (is_lencode (w_s (b_w b)))) (ir_have (w_r (b_w b))) (ir_left (w_r (b_w b)))
                    (ir_bits (w_r (b_w b))) (ir_hold (w_r (b_w b))) (is_lenbits (w_s (b_w b)))
                    (cat (is_codes (w_s (b_w b))) (is_lencode (w_s (b_w b))))
                    F2 F26 V20 V19 V21 V18 ltac:(lia) ltac:(rewrite Zminus_mod, Csp3; reflexivity) CS1 CS2 CS3
                    ltac:(lia) TA0 TAn Hhv Hlf Hb Hh64 ltac:(lia) ltac:(lia) Hslow T120 T104 TAB F120 Miss)
          as (R0 & MS0 & R0_8 & R0_10 & R0_11 & R0_12 & R0_24 & FR0).
        rewrite ls_A_eq in MS0.
        assert (HF0 : IBFIXL v R0) by (unfold IBFIXL; rewrite !FR0 by reflexivity; exact (IBFIX_L v R HF)).
        assert (HV0 : IBVARS v (b_w b) R0) by (unfold IBVARS; cbv zeta; rewrite !FR0 by reflexivity; exact HV).
        pose proof (ls_loop1 v C 7 b I0 R0 M ext HM HF0 HV0 R0_8 R0_10 R0_11 Hm T Hext Hcofs Hh Hb Hin
                      ltac:(change (Z.of_nat (S 7)) with 8; lia) Miss) as LP.
        destruct (DECODE_k 8 (is_lencode (w_s (b_w b))) (fun h => BITSv h (is_lenbits (w_s (b_w b)))) code_bits (b_w b))
          as [h1 w1 | w1 | rc w1]; [| | exact LP].
        + destruct LP as (R2 & M2 & MS2 & MF2 & HM2 & HF2 & HV2 & Q10 & Q11 & Q12 & Q24 & Es & Ec & Ep & El
                          & Hh2 & Hb2 & Eh1 & Hcb1 & Hin1).
          exists R2, M2. split; [exact (msteps_trans DPImg.psegs _ _ _ MS0 MS2)|].
          split; [exact MF2|]. split; [exact HM2|]. split; [exact HF2|]. split; [exact HV2|]. split; [exact Q10|].
          split; [exact Q12|]. split; [exact Q24|].
          split; [exact Es|]. split; [exact Ec|]. split; [exact Ep|]. split; [exact El|]. split; [exact Hh2|].
          split; [exact Hb2|]. split; [exact Eh1|]. split; [exact Hcb1 | exact Hin1].
        + destruct LP as (R2 & M2 & MS2 & MF2 & HM2 & HF2 & Hz2 & Q27 & Q19 & Q10 & Q11 & Q1).
          exists R2, M2. split; [exact (msteps_trans DPImg.psegs _ _ _ MS0 MS2)|].
          split; [exact MF2|]. split; [exact HM2|]. split; [exact HF2|]. split; [exact Hz2|]. split; [exact Q27|].
          split; [exact Q19|]. split; [exact Q10|]. split; [exact Q11 | exact Q1]. }
    destruct (DECODE1 (is_lencode (w_s (b_w b))) (is_lenbits (w_s (b_w b))) (b_w b)) as [h1 w1 | w1 | rc w1] eqn:E1;
      [| | contradiction].
    2:{ (* no input at the first level *)
      rewrite (lsym_leave1 (b_w b) w1 E1).
      destruct L1 as (R1 & M1 & MS1 & MF1 & HM1 & HF1 & Hz1 & Q27 & Q19 & Q10 & Q11 & Q1).
      destruct (ib_in_null_at v C ls_R b w1 I0 R1 M1 ls_R_ret ls_ret_fail' HM1 HF1 Hz1 Q27 Q19 Q10 Q11 Q1 Hn Hz)
        as (R2 & M2 & MS2 & MF2 & HM2 & HF2 & HL2 & Q25 & Q8).
      exists R2, M2. split; [exact (msteps_trans DPImg.psegs _ _ _ MS1 MS2)|].
      split; [eapply ib_mframe_trans; [exact MF1 | exact MF2]|].
      split; [exact HM2|]. split; [exact HF2|]. split; [exact HL2|]. split; [exact Q25 | exact Q8]. }
    destruct L1 as (R1 & M1 & MS1 & MF1 & HM1 & HF1 & HV1 & Q10 & Q12 & Q24 & Es & Ec & Ep & El
                    & Hh1 & Hb1 & Eh1 & Hcb1 & Hin1).
    pose proof HV1 as (V18' & V21' & V20' & V27' & V19'). pose proof HF1 as (F2' & F26' & F22' & F9' & F23' & F3' & F4').
    pose proof (tab1_facts LENS _ _ ext (ir_hold (w_r w1)) T ltac:(lia)) as X1. cbv zeta in X1.
    rewrite <- Eh1 in X1. destruct X1 as (Ix1 & _ & Bcb1 & Cases).
    assert (Hh64' : 0 <= ir_hold (w_r w1) < 2 ^ 64)
      by (assert (2 ^ ir_bits (w_r w1) <= 2 ^ 64) by (apply Z.pow_le_mono_r; lia); lia).
    assert (WS1 : forall x : word, bc_S v + 108 <= bv_unsigned x < bc_S v + 112 -> M1 x <> None).
    { intros x Hx. destruct MF1 as (G & _). apply G, MmS. lia. }
    pose proof (code_bits_range h1) as Rb1. pose proof (code_val_range h1) as Rv1. pose proof (code_op_range h1) as Ro1.
    pose proof HM1 as HM1'. destruct HM1' as [Mrod1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Marr1].
    cbn [b_w bset_w] in Marr1. rewrite Es in Marr1.
    destruct (ib_tab_cells v C _ M1 _ Mrod1 Marr1 Hcofs) as (TAB1 & _ & _ & _).
    destruct (lsym_islink h1) eqn:L.
    - (* ===== a link: the second level ===== *)
      apply lsym_islink_iff in L as Lop.
      destruct Cases as [(Cop & _) | (Op1 & Ob & SUB)]; [exfalso; lia|].
      assert (L2b : forall h', 0 <= h' ->
                      0 <= ls_idx2 h1 h' < cext (is_lencode (w_s (b_w b)))
                      /\ code_bits h1 + code_bits (cat (is_codes (w_s (b_w b))) (is_lencode (w_s (b_w b))) (ls_idx2 h1 h'))
                         <= 15).
      { intros h' Hh'. destruct (SUB h' Hh') as (J1 & _ & J3). pose proof (term_ok_bits _ _ _ J3). lia. }
      destruct (L2b (ir_hold (w_r w1)) ltac:(lia)) as (Ix2 & Bs2).
      pose proof (code_bits_range (cat (is_codes (w_s (b_w b))) (is_lencode (w_s (b_w b)))
                                       (ls_idx2 h1 (ir_hold (w_r w1))))) as Rb2.
      (* zlib 1.4 (                 ): the link path spills out (s1) to FR + 16, then strm (s11) to FR + 8 *)
      assert (Ofo : 0 < AddrP.f_ib_out < 2 ^ 63) by (vm_compute; split; reflexivity).
      pose proof (ibmem_spo v C (bset_w b w1) I0 _ 8 (bc_ZP v) ltac:(lia)
                    (ibmem_spo v C (bset_w b w1) I0 M1 16 AddrP.f_ib_out ltac:(lia) HM1)) as HMs.
      unfold IB_FRAME in HMs.
      assert (MFs : ib_mframe v M1 (wbytes (wbytes M1 (zw (bc_sp v - 240 + 16)) (Z_to_le_bytes 8 AddrP.f_ib_out))
                                           (zw (bc_sp v - 240 + 8)) (Z_to_le_bytes 8 (bc_ZP v))))
        by (eapply ib_mframe_trans;
            [| apply ib_mframe_w; unfold IB_FRAME; rewrite ?length_Z_to_le_bytes; lia];
            apply ib_mframe_w; unfold IB_FRAME; rewrite ?length_Z_to_le_bytes; lia).
      assert (Csp0 : cell DPImg.psegs (wbytes (wbytes M1 (zw (bc_sp v - 240 + 16)) (Z_to_le_bytes 8 AddrP.f_ib_out))
                                              (zw (bc_sp v - 240 + 8)) (Z_to_le_bytes 8 (bc_ZP v)))
                       (bc_sp v - 240 + 8) 8 (bc_ZP v)) by (apply cell_write_same; lia).
      assert (Csp16 : cell DPImg.psegs (wbytes (wbytes M1 (zw (bc_sp v - 240 + 16)) (Z_to_le_bytes 8 AddrP.f_ib_out))
                                               (zw (bc_sp v - 240 + 8)) (Z_to_le_bytes 8 (bc_ZP v)))
                        (bc_sp v - 240 + 16) 8 AddrP.f_ib_out)
        by (apply cell_write_other; [apply cell_write_same; lia | lia | lia | lia
                                    | rewrite length_Z_to_le_bytes; lia | rewrite length_Z_to_le_bytes; lia]).
      assert (WF : forall x : word, bc_sp v - 240 + 8 <= bv_unsigned x < bc_sp v - 240 + 24 -> M1 x <> None).
      { intros x Hx. destruct MF1 as (G & _). apply G, MmF. lia. }
      assert (HF1s : IBFIXS1 v R1) by (exact (conj F2' (conj F26' (conj F22' (conj (proj1 F23') (conj F3' F4')))))).
      assert (L2 : match DECODE2 (is_lencode (w_s (b_w b))) h1 w1 with
                   | ARun h2 w2 => exists R2 M2,
                       msteps DPImg.psegs (mkst R1 (zw ls_B) M1 s6p_rom) (mkst R2 (zw ls_C2) M2 s6p_rom)
                       /\ ib_mframe v M1 M2 /\ IBMEM v (bset_w b w2) I0 M2 /\ IBFIXS1 v R2 /\ IBVARS v w2 R2
                       /\ getr R2 25 = zw (code_bits h1)
                       /\ getr R2 13 = zw (ib_codeptr v (is_lencode (w_s (b_w b))) + 4 * ls_idx2 h1 (ir_hold (w_r w2)))
                       /\ getr R2 12 = zw (code_bits h2) /\ cell DPImg.psegs M2 (bc_sp v - 240 + 8) 8 (bc_ZP v)
                       /\ cell DPImg.psegs M2 (bc_sp v - 240 + 16) 8 AddrP.f_ib_out
                       /\ w_s w2 = w_s w1 /\ w_c w2 = w_c w1
                       /\ ir_put (w_r w2) = ir_put (w_r w1) /\ ir_left (w_r w2) = ir_left (w_r w1)
                       /\ 0 <= ir_hold (w_r w2) < 2 ^ ir_bits (w_r w2) /\ 0 <= ir_bits (w_r w2) < 64
                       /\ h2 = cat (is_codes (w_s (b_w b))) (is_lencode (w_s (b_w b))) (ls_idx2 h1 (ir_hold (w_r w2)))
                       /\ code_bits h1 + code_bits h2 <= ir_bits (w_r w2)
                       /\ (forall j, 0 <= j < ir_have (w_r w2) ->
                                     0 <= arr_get (ic_input (w_c w2)) (ir_next (w_r w2) + j) < 256)
                   | ALeave w2 => exists R2 M2,
                       msteps DPImg.psegs (mkst R1 (zw ls_B) M1 s6p_rom) (mkst R2 (zw AddrP.f_ib_in) M2 s6p_rom)
                       /\ ib_mframe v M1 M2 /\ IBMEM v (bset_w b w2) I0 M2 /\ IBFIXS1 v R2 /\ ir_have (w_r w2) = 0
                       /\ cell DPImg.psegs M2 (bc_sp v - 240 + 8) 8 (bc_ZP v)
                       /\ cell DPImg.psegs M2 (bc_sp v - 240 + 16) 8 AddrP.f_ib_out
                       /\ getr R2 20 = zw (ir_left (w_r w2))
                       /\ getr R2 10 = zw (bc_CP v) /\ getr R2 11 = zw (bc_sp v - 240 + 128) /\ getr R2 1 = zw ls_R2
                   | ARet _ _ => False
                   end).
      { change (DECODE2 (is_lencode (w_s (b_w b))) h1 w1)
          with (DECODE_k 8 (is_lencode (w_s (b_w b))) (ls_idx2 h1) (fun here => wrap32 (code_bits h1 + code_bits here)) w1).
        destruct (Z_le_gt_dec (code_bits h1 + code_bits (cat (is_codes (w_s (b_w b))) (is_lencode (w_s (b_w b)))
                                                               (ls_idx2 h1 (ir_hold (w_r w1)))))
                              (ir_bits (w_r w1))) as [Hit2|Miss2].
        - rewrite decode_k_hit by (cbv beta; rewrite code_at_cat, Es, wrap32_id by lia; exact Hit2).
          rewrite code_at_cat, Es.
          destruct (ls_link_hit M1 R1 (bc_sp v - 240) (bc_ZP v) AddrP.f_ib_out (ib_codeptr v (is_lencode (w_s (b_w b))))
                      (cext (is_lencode (w_s (b_w b)))) (BITSv (ir_hold (w_r w1)) (is_lenbits (w_s (b_w b))))
                      (ir_hold (w_r w1)) (ir_bits (w_r w1)) (cat (is_codes (w_s (b_w b))) (is_lencode (w_s (b_w b))))
                      F2' F9' (proj2 F23') Q10 Q12 ltac:(rewrite <- Eh1; exact Q24) V18' V21' ltac:(lia)
                      ltac:(rewrite Zminus_mod, Csp3; reflexivity) ltac:(lia) ltac:(lia) TA0 TAn ltac:(lia) ltac:(lia) TAB1
                      ltac:(rewrite <- Eh1; lia) ltac:(rewrite <- Eh1; lia) Hh64' ltac:(rewrite <- Eh1; lia)
                      ltac:(rewrite <- Eh1; lia) WF ltac:(rewrite <- Eh1; exact Hit2))
            as (R2 & MS2 & R2_13 & R2_12 & R2_25 & R2_8 & FR2).
          rewrite <- Eh1 in R2_13, R2_12, R2_25, R2_8.
          exists R2, (wbytes (wbytes M1 (zw (bc_sp v - 240 + 16)) (Z_to_le_bytes 8 AddrP.f_ib_out))
                             (zw (bc_sp v - 240 + 8)) (Z_to_le_bytes 8 (bc_ZP v))).
          split; [exact MS2|]. split; [exact MFs|]. split; [exact HMs|].
          split; [unfold IBFIXS1; rewrite !FR2 by reflexivity; exact HF1s|].
          split; [unfold IBVARS; cbv zeta; rewrite !FR2 by reflexivity; exact HV1|].
          split; [rewrite FR2 by reflexivity; exact Q24|]. split; [exact R2_13|]. split; [exact R2_12|].
          split; [exact Csp0|]. split; [exact Csp16|].
          split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
          split; [exact Hh1|]. split; [exact Hb1|]. split; [reflexivity|]. split; [exact Hit2 | exact Hin1].
        - apply Z.gt_lt in Miss2.
          destruct (ls_link_miss M1 R1 (bc_sp v - 240) (bc_ZP v) AddrP.f_ib_out (ib_codeptr v (is_lencode (w_s (b_w b))))
                      (cext (is_lencode (w_s (b_w b)))) (BITSv (ir_hold (w_r w1)) (is_lenbits (w_s (b_w b))))
                      (ir_hold (w_r w1)) (ir_bits (w_r w1)) (cat (is_codes (w_s (b_w b))) (is_lencode (w_s (b_w b))))
                      F2' F9' (proj2 F23') Q10 Q12 ltac:(rewrite <- Eh1; exact Q24) V18' V21' ltac:(lia)
                      ltac:(rewrite Zminus_mod, Csp3; reflexivity) ltac:(lia) ltac:(lia) TA0 TAn ltac:(lia) ltac:(lia) TAB1
                      ltac:(rewrite <- Eh1; lia) ltac:(rewrite <- Eh1; lia) Hh64' ltac:(rewrite <- Eh1; lia)
                      ltac:(rewrite <- Eh1; lia) WF ltac:(rewrite <- Eh1; exact Miss2))
            as (R2 & MS2 & R2_13 & R2_12 & R2_25 & R2_8 & R2_9 & FR2).
          rewrite <- Eh1 in R2_13, R2_12, R2_25, R2_8.
          assert (HF2s : IBFIXS1 v R2) by (unfold IBFIXS1; rewrite !FR2 by reflexivity; exact HF1s).
          assert (HV2 : IBVARS v (b_w (bset_w b w1)) R2)
            by (unfold IBVARS; cbv zeta; rewrite !FR2 by reflexivity; exact HV1).
          pose proof (ls_loop2 v C 7 (bset_w b w1) I0 R2 _ h1 HMs HF2s HV2
                        ltac:(cbn [b_w bset_w]; rewrite Es; exact Hm) ltac:(cbn [b_w bset_w]; rewrite Es; exact Hcofs)
                        R2_9 ltac:(rewrite FR2 by reflexivity; cbn [b_w bset_w]; rewrite Es; exact Q10)
                        ltac:(rewrite FR2 by reflexivity; exact Q24) R2_8 R2_25 ltac:(unfold IB_FRAME; exact Csp0)
                        ltac:(unfold IB_FRAME; exact Csp16) ltac:(lia) ltac:(lia) ltac:(cbn [b_w bset_w]; rewrite Es; exact L2b) Hh1
                        ltac:(cbn [b_w bset_w]; lia) Hin1 ltac:(change (Z.of_nat (S 7)) with 8; cbn [b_w bset_w]; lia)
                        ltac:(cbn [b_w bset_w]; rewrite Es; exact Miss2)) as LP.
          change (b_w (bset_w b w1)) with w1 in LP. rewrite Es in LP.
          destruct (DECODE_k 8 (is_lencode (w_s (b_w b))) (ls_idx2 h1) (fun here => wrap32 (code_bits h1 + code_bits here))
                      w1) as [h2 w2 | w2 | rc w2]; [| | exact LP].
          + destruct LP as (R3 & M3 & MS3 & MF3 & HM3 & HF3 & HV3 & Q9 & Q10' & Q24' & Q8 & Q25' & Q13 & Q12' & Qsp
                            & Qsp16 & Es2 & Ec2 & Ep2 & El2 & Hh2 & Hb2 & Eh2 & Hcb2 & Hin2).
            exists R3, M3. split; [exact (msteps_trans DPImg.psegs _ _ _ MS2 MS3)|].
            split; [eapply ib_mframe_trans; [exact MFs | exact MF3]|].
            split; [exact HM3|]. split; [exact HF3|]. split; [exact HV3|]. split; [exact Q24'|].
            split; [exact Q13|]. split; [exact Q12'|]. split; [unfold IB_FRAME in Qsp; exact Qsp|].
            split; [unfold IB_FRAME in Qsp16; exact Qsp16|].
            split; [rewrite Es2, Es; reflexivity|]. split; [exact Ec2|]. split; [exact Ep2|]. split; [exact El2|].
            split; [exact Hh2|]. split; [exact Hb2|]. split; [exact Eh2|]. split; [exact Hcb2 | exact Hin2].
          + destruct LP as (R3 & M3 & MS3 & MF3 & HM3 & HF3 & Hz3 & Qsp & Qsp16 & Q19 & Q10' & Q11 & Q1).
            exists R3, M3. split; [exact (msteps_trans DPImg.psegs _ _ _ MS2 MS3)|].
            split; [eapply ib_mframe_trans; [exact MFs | exact MF3]|].
            split; [exact HM3|]. split; [exact HF3|]. split; [exact Hz3|].
            split; [unfold IB_FRAME in Qsp; exact Qsp|]. split; [unfold IB_FRAME in Qsp16; exact Qsp16|].
            split; [exact Q19|]. split; [exact Q10'|].
            split; [exact Q11 | exact Q1]. }
      destruct (DECODE2 (is_lencode (w_s (b_w b))) h1 w1) as [h2 w2 | w2 | rc w2] eqn:E2; [| | contradiction].
      2:{ (* no input at the second level *)
        rewrite (lsym_leave2 (b_w b) h1 w1 w2 E1 L E2).
        destruct L2 as (R2 & M2 & MS2 & MF2 & HM2 & (G2 & G26 & G22 & G23 & G3 & G4) & Hz2 & Qsp & Qsp16 & Q19 & Q10'
                        & Q11 & Q1).
        destruct (ib_in_null_at_s1 v C ls_R2 b w2 I0 R2 M2 ls_R2_ret ls_ret2_fail' HM2 ltac:(unfold IB_FRAME; exact Qsp)
                    ltac:(unfold IB_FRAME; exact Qsp16) G2 G26 G22 G23 G3 G4 Hz2 Q19 Q10' Q11 Q1 Hn Hz)
          as (R3 & M3 & MS3 & MF3 & HM3 & HF3 & HL3 & Q25' & Q8).
        exists R3, M3.
        split; [exact (msteps_trans DPImg.psegs _ _ _ MS1 (msteps_trans DPImg.psegs _ _ _ MS2 MS3))|].
        split; [eapply ib_mframe_trans; [exact MF1 | eapply ib_mframe_trans; [exact MF2 | exact MF3]]|].
        split; [exact HM3|]. split; [exact HF3|]. split; [exact HL3|]. split; [exact Q25' | exact Q8]. }
      rewrite (lsym_link (b_w b) h1 w1 h2 w2 E1 L E2).
      destruct L2 as (R2 & M2 & MS2 & MF2 & HM2 & HF2 & HV2 & Q24' & Q13 & Q12' & Qsp & Qsp16 & Es2 & Ec2 & Ep2 & El2
                      & Hh2 & Hb2 & Eh2 & Hcb2 & Hin2).
      pose proof HF2 as (G2 & G26 & G22 & G23 & G3 & G4). pose proof HV2 as (W18 & W21 & W20 & W27 & W19).
      destruct (SUB (ir_hold (w_r w2)) ltac:(lia)) as (_ & NL2 & TM2). rewrite <- Eh2 in NL2, TM2.
      pose proof (term_ok_bits _ _ _ TM2) as Bcb2.
      assert (WS2 : forall x : word, bc_S v + 108 <= bv_unsigned x < bc_S v + 112 -> M2 x <> None).
      { intros x Hx. destruct MF2 as (G & _). apply WS1 in Hx. exact (G x Hx). }
      assert (F120' : cell DPImg.psegs M2 (bc_sp v - 240 + 120) 8 (bc_CP v)).
      { pose proof HM2 as HM2'. destruct HM2' as [_ _ _ _ _ _ _ _ _ _ _ _ _ _ Mfr2 _ _ _ _ _ _].
        destruct Mfr2 as (_ & F & _). unfold IB_FRAME in F. exact F. }
      pose proof HM2 as HM2'. destruct HM2' as [Mrod2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Marr2].
      cbn [b_w bset_w] in Marr2. rewrite Es2, Es in Marr2.
      destruct (ib_tab_cells v C _ M2 _ Mrod2 Marr2 Hcofs) as (TAB2 & _ & _ & _).
      destruct (ls_end2 M2 R2 (bc_sp v - 240) (bc_S v) (bc_ZP v) AddrP.f_ib_out (ib_codeptr v (is_lencode (w_s (b_w b))))
                  (cext (is_lencode (w_s (b_w b)))) (ls_idx2 h1 (ir_hold (w_r w2))) (code_bits h1) (ir_hold (w_r w2))
                  (ir_bits (w_r w2)) (cat (is_codes (w_s (b_w b))) (is_lencode (w_s (b_w b))))
                  G2 G26 Q13 ltac:(rewrite <- Eh2; exact Q12') Q24' W18 W21 ltac:(lia)
                  ltac:(rewrite Zminus_mod, Csp3; reflexivity) CS1 CS2 CS3 ltac:(lia) ltac:(lia) TA0 TAn
                  ltac:(destruct (L2b (ir_hold (w_r w2)) ltac:(lia)) as (J & _); exact J) TAB2 ltac:(lia)
                  ltac:(assert (2 ^ ir_bits (w_r w2) <= 2 ^ 64) by (apply Z.pow_le_mono_r; lia); lia)
                  ltac:(rewrite <- Eh2; lia) Qsp Qsp16 WS2)
        as (R3 & MS3 & R3_18 & R3_21 & R3_24 & R3_8 & R3_11 & R3_9 & R3_25 & FR3).
      rewrite <- Eh2 in R3_18, R3_21, R3_24, R3_8, R3_11, MS3.
      pose proof (ibmem_sfree v C (bset_w b w2) I0 M2 (bc_S v + 108) (Z_to_le_bytes 4 (code_val h2)) HM2
                    ltac:(right; left; rewrite length_Z_to_le_bytes; lia)) as HM3.
      eexists R3, _.
      split; [exact (msteps_trans DPImg.psegs _ _ _ MS1 (msteps_trans DPImg.psegs _ _ _ MS2 MS3))|].
      split; [eapply ib_mframe_trans; [exact MF1 | eapply ib_mframe_trans; [exact MF2|]];
              apply ib_mframe_w; [lia | rewrite length_Z_to_le_bytes; lia | right; left; rewrite length_Z_to_le_bytes; lia]|].
      split.
      { apply (ibmem_same v (bset_w b w2) I0 _ _ HM3); cbn [b_w bset_w lsym_len lsym_drop w_s w_c w_r wset_s wset_r];
          try reflexivity; repeat split; reflexivity. }
      split; [unfold IBFIXL; refine (conj _ (conj _ (conj _ (conj R3_9 (conj (conj _ R3_25) (conj _ _))))));
              rewrite FR3 by reflexivity; assumption|].
      split.
      { unfold IBVARS. cbv zeta. cbn [lsym_len lsym_drop w_r wset_s wset_r irset_bits irset_hold ir_hold ir_bits ir_have
          ir_put ir_left].
        rewrite !Z.shiftr_div_pow2 by lia.
        rewrite (wrap32_id (ir_bits (w_r w2) - code_bits h1)) by lia.
        rewrite (wrap32_id (ir_bits (w_r w2) - code_bits h1 - code_bits h2)) by lia.
        split; [exact R3_18|]. split; [exact R3_21|]. rewrite !FR3 by reflexivity.
        split; [exact W20|]. split; [exact W27 | exact W19]. }
      split; [exact R3_8|]. split; [exact R3_11|]. split; [exact R3_24|].
      split; [apply cell_write_same; lia|].
      split; [cbn [lsym_len lsym_drop w_s wset_s wset_r]; rewrite Es2, Es; reflexivity|].
      split; [cbn [lsym_len lsym_drop w_c wset_s wset_r]; rewrite Ec2; exact Ec|].
      split; [cbn [lsym_len lsym_drop w_r wset_s wset_r irset_bits irset_hold ir_put]; rewrite Ep2; exact Ep|].
      split; [cbn [lsym_len lsym_drop w_r wset_s wset_r irset_bits irset_hold ir_left]; rewrite El2; exact El|].
      cbn [lsym_len lsym_drop w_r w_c wset_s wset_r irset_bits irset_hold ir_hold ir_bits ir_have ir_next].
      rewrite !Z.shiftr_div_pow2 by lia.
      rewrite (wrap32_id (ir_bits (w_r w2) - code_bits h1)) by lia.
      rewrite (wrap32_id (ir_bits (w_r w2) - code_bits h1 - code_bits h2)) by lia.
      split; [pose proof (drop_lt (ir_hold (w_r w2)) (ir_bits (w_r w2)) (code_bits h1) Hh2 ltac:(lia)) as D1;
              pose proof (drop_lt (ir_hold (w_r w2) / 2 ^ code_bits h1) (ir_bits (w_r w2) - code_bits h1)
                                  (code_bits h2) D1 ltac:(lia)) as D2;
              exact D2|].
      split; [lia|]. split; [exact Hin2|]. split; [exact NL2|].
      apply (term_ok_mono _ (15 - is_lenbits (w_s (b_w b)))); [lia | exact TM2].
    - (* ===== not a link ===== *)
      assert (Lop : code_op h1 = 0 \/ 16 <= code_op h1).
      { destruct (Z_le_gt_dec 1 (code_op h1)); [|lia].
        destruct (Z_le_gt_dec (code_op h1) 15); [|lia]. exfalso.
        assert (X : lsym_islink h1 = true) by (apply lsym_islink_iff; lia). congruence. }
      destruct Cases as [(_ & TM1) | (Op1 & _)]; [|exfalso; lia].
      rewrite (lsym_term (b_w b) h1 w1 E1 L).
      destruct (ls_term M1 R1 (bc_S v) (ib_codeptr v (is_lencode (w_s (b_w b)))) (cext (is_lencode (w_s (b_w b))))
                  (BITSv (ir_hold (w_r w1)) (is_lenbits (w_s (b_w b)))) (ir_hold (w_r w1)) (ir_bits (w_r w1))
                  (cat (is_codes (w_s (b_w b))) (is_lencode (w_s (b_w b))))
                  Q12 ltac:(rewrite <- Eh1; exact Q24) V18' V21' F26' CS1 CS2 CS3 TA0 TAn ltac:(lia) TAB1
                  ltac:(rewrite <- Eh1; exact Lop) Hh64' ltac:(rewrite <- Eh1; lia) WS1)
        as (R2 & MS2 & R2_18 & R2_21 & R2_8 & R2_11 & FR2).
      rewrite <- Eh1 in R2_18, R2_21, R2_8, R2_11, MS2.
      eexists R2, _. split; [exact (msteps_trans DPImg.psegs _ _ _ MS1 MS2)|].
      split; [eapply ib_mframe_trans; [exact MF1|];
              apply ib_mframe_w; [lia | rewrite length_Z_to_le_bytes; lia | right; left; rewrite length_Z_to_le_bytes; lia]|].
      split.
      { apply (ibmem_same v (bset_w b w1) I0); [| ..]; cbn [b_w bset_w lsym_len lsym_drop w_s w_c w_r wset_s wset_r];
          try reflexivity; [| repeat split; reflexivity].
        apply ibmem_sfree; [exact C | exact HM1 | right; left; rewrite length_Z_to_le_bytes; lia]. }
      split; [unfold IBFIXL; rewrite !FR2 by reflexivity; exact HF1|].
      split.
      { unfold IBVARS. cbv zeta. cbn [lsym_len lsym_drop w_r wset_s wset_r irset_bits irset_hold ir_hold ir_bits ir_have
          ir_put ir_left].
        rewrite Z.shiftr_div_pow2 by lia. rewrite wrap32_id by lia.
        split; [exact R2_18|]. split; [exact R2_21|]. rewrite !FR2 by reflexivity.
        split; [exact V20'|]. split; [exact V27' | exact V19']. }
      split; [exact R2_8|]. split; [exact R2_11|]. split; [rewrite FR2 by reflexivity; exact Q24|].
      split; [apply cell_write_same; lia|].
      split; [cbn [lsym_len lsym_drop w_s wset_s wset_r]; rewrite Es; reflexivity|].
      split; [cbn [lsym_len lsym_drop w_c wset_s wset_r]; exact Ec|].
      split; [cbn [lsym_len lsym_drop w_r wset_s wset_r irset_bits irset_hold ir_put]; exact Ep|].
      split; [cbn [lsym_len lsym_drop w_r wset_s wset_r irset_bits irset_hold ir_left]; exact El|].
      cbn [lsym_len lsym_drop w_r w_c wset_s wset_r irset_bits irset_hold ir_hold ir_bits ir_have ir_next].
      rewrite Z.shiftr_div_pow2 by lia. rewrite wrap32_id by lia.
      split; [exact (drop_lt _ _ _ Hh1 (conj (proj1 (code_bits_range h1)) Hcb1))|].
      split; [lia|]. split; [exact Hin1|].
      split; [apply is_linkop_false; lia | apply (term_ok_mono _ (is_lenbits (w_s (b_w b)))); [lia | exact TM1]].
  Qed.
End Sym.
End FXG.
