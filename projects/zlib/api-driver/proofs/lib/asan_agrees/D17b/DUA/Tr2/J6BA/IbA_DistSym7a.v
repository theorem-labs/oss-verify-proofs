(* ZIB_A, arm group LEN (g-residue,           ): the distance symbol, whole, over the walk's relation on the dsl ASan
   image (the twin of                's ds_dec): from the distance code dist_S (after the length's extra bits), the
   model's dist_rest up to its tail against the machine. A symbol ends at the invalid-code test ds_E with the state
   after DROPBITS (both levels' bits on the second-level path). A dry input ends at inf_leave, in() having nothing
   left. The decode writes only `next` (NF + 32).
   zlib 1.4 (G, subagent of           ,           ): dist_S = + 0x1b48, ds_E = + 0x1e38. The premises are IBFIXL,
   IbA_Sto6a.IBVARS3S and TWO register facts of unit-d's dist_entryA: s8 (x24) = S + 140, the address of distbits, and
   s4 (x20) = (S + 108) / 8 + SHB, the shadow address of state->mode, kept through the distance half. At ds_E:
   a1 = op & 64, a3 = op, a4 = val, s10 = the in() pointer and s6 = strm again (both reloaded at dist_B from frames
   400 / 264, so IBFIX holds), s3 = left, s4 as at the entry, IBVARS3S (a2 is a temporary; put stays in frame 296).
   in() refusing goes through the stub + 0x2750 at both levels (IbIn6a.ib_in_null_at2; the second level's return
   frees a4 too: ib_in_null_at2w here). *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.J6BP Require Import IbA_LenSp. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6BP Require Import IbA_LenSym2p. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6BP Require Import IbA_LenSym0p. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6BP Require Import IbA_LenTabp. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6BP Require Import IbA_Dist0p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6BP Require IbA_LenSym5p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbCtx6a IbLib6a IbMem6a IbIn6a IbFp6a IbA_Sto6a IbA_LenTaba IbA_LenFast2a IbA_DistPre IbA_DistSym1a IbA_DistSym1c IbA_DistSym2a IbA_DistSym2b IbA_DistSym5a IbA_DistSym6a.
Import ListNotations.
Local Open Scope Z_scope.
#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Local Ltac fsl Hfr :=
  apply (ib_fslot _ _); [exact Hfr | unfold ib_fslots; cbn [In]; repeat (first [left; reflexivity | right])].

(* J6BP/IbA_Dist9p's *)
Lemma land240_small : forall op, 0 <= op < 16 -> Z.land op 240 = 0.
Proof.
  intros op H.
  assert (Hc : op = 0 \/ op = 1 \/ op = 2 \/ op = 3 \/ op = 4 \/ op = 5 \/ op = 6 \/ op = 7 \/ op = 8 \/ op = 9
               \/ op = 10 \/ op = 11 \/ op = 12 \/ op = 13 \/ op = 14 \/ op = 15) by lia.
  repeat (destruct Hc as [E|Hc]; [rewrite E; reflexivity|]). rewrite Hc. reflexivity.
Qed.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.
Section Sym.
  Variable v : ibcv.
  Hypothesis C : ibctx v.
  Variable RNG : footprint.
  Hypothesis FP : IBFP v RNG.
  Local Abbreviation S := (bc_S v). Local Abbreviation FA := (fa_of (bc_sp v)).
  Local Abbreviation NF := (bc_NF v). Local Abbreviation CP := (bc_CP v). Local Abbreviation CSP := (bc_CSP v).

  (** DROPBITS touches nothing IBMEM reads *)
  Lemma ibmem_drop : forall (b : ibst) (w : iw) (n I0 : Z) (M : word -> option byte),
    IBMEM v (bset_w b w) I0 M -> IBMEM v (bset_w b (lsym_drop n w)) I0 M.
  Proof.
    intros b w n I0 M HM. destruct HM.
    constructor; cbn [b_w b_i b_o bset_w lsym_drop w_s w_c w_r wset_r irset_bits irset_hold ir_next ir_have ir_put]
      in *; assumption.
  Qed.

  (** IbIn6a.ib_in_null_at2 (the stub + 0x2750), for a return path that frees a4 as well as s5 (the distance code's
      second level, IbA_DistSym2b.ds_ret2_null). IBFIX set (          ): lxA_leave_post asks IBFIX; s6 = strm comes
      from the stub's reload (IbIn6a.in_fail_run2's `getr R' 22 = zw ZP`); the premise stays IBFIXL. *)
  Lemma ib_in_null_at2w : forall (ra : Z) (bx : ibst) (w : iw) (I : Z) (R : bvmap 5 word) (M : word -> option byte),
    ret_ok (zw ra) ->
    (forall (M0 : word -> option byte) (R0 : bvmap 5 word), getr R0 10 = zw 0 ->
       exists R0', mstepsF s6a_segs RNG (mkst R0 (zw ra) M0 s6a_rom) (mkst R0' (zw pcb_innull2) M0 s6a_rom)
                   /\ (forall q, reg_in q [14; 21]%bv = false -> getr R0' q = getr R0 q)) ->
    IBMEM v (bset_w bx w) I M -> IBFIXL v R -> ir_have (w_r w) = 0 ->
    cell s6a_segs M (FA + 392) 8 (ir_left (w_r w)) ->
    getr R 10 = zw CP -> getr R 11 = zw (NF + 32) -> getr R 1 = zw ra ->
    snd (ZArmsGen.ib_in (b_i bx)) = [] -> zlength (snd (b_i bx)) < 2 ^ 31 ->
    exists R' M', mstepsF s6a_segs RNG (mkst R (zw AddrA.f_ib_in) M s6a_rom) (mkst R' (zw pcb_leave) M' s6a_rom)
      /\ lxA_leave_post v bx w M R' M'.
  Proof using C FP.
    intros ra bx w I R M RET RF HM HF Hh0 CL G10 G11 G1 Hn Hz.
    pose proof (bx_NF v C) as (CNF1 & CNF2 & CNF3). pose proof (bx_CSP v C) as (CC'1 & CC'2 & CC'3).
    pose proof (bx_sp v C) as (Csp1 & Csp2 & Csp3 & Csp4). pose proof (bx_ZP v C) as (CZ1 & CZ2 & CZ3).
    pose proof (fa_of_bounds (bc_sp v)) as (Fa1 & Fa2).
    pose proof HF as (F2 & F8 & F9 & F23 & F24 & F3 & F4).
    pose proof (bm_fr _ _ _ _ HM) as (_ & Fsl).
    assert (C264 : cell s6a_segs M (FA + 264) 8 (bc_ZP v)).
    { apply Fsl. unfold ib_fslots. cbn [In]. repeat (first [left; reflexivity | right]). }
    destruct (in_null_call v C RNG FP ra bx w I R M RET HM F2 G10 G11 G1 Hn Hz) as (R2 & MS2 & R2_10 & FR2).
    set (M1 := wbytes M (zw (CSP - 8)) (Z_to_le_bytes 8 (bv_unsigned (zw ra)))) in *.
    destruct (RF M1 R2 R2_10) as (R3 & MS3 & FR3).
    pose proof (bx_d_fC v C) as DfC. pose proof (bx_d_fN v C) as DfN.
    unfold IB_CSTK, IB_NFR, IB_SAVE in *.
    assert (C264' : cell s6a_segs M1 (FA + 264) 8 (bc_ZP v)).
    { subst M1. apply cell_write_other; [exact C264 | ..];
        rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ]; lia. }
    destruct (in_fail_run2 RNG M1 R3 (NF + 32) FA (bc_ZP v)
                ltac:(rewrite FR3, FR2 by reflexivity; exact F23) ltac:(rewrite FR3, FR2 by reflexivity; exact F9)
                ltac:(lia) ltac:(lia) ltac:(lia)
                ltac:(intros x Hx; apply wbytes_grows, (bm_map_N _ _ _ _ HM); unfold IB_NFR; lia)
                ltac:(lia) C264' (fp_nfslot v RNG FP) (fp_frame472 v RNG FP C))
      as (R4 & MS4 & R4_21 & R4_24 & R4_19 & R4_22 & FR4).
    set (M' := wbytes M1 (zw (NF + 32)) (Z_to_le_bytes 8 0)).
    exists R4, M'.
    split; [exact (mstepsF_trans s6a_segs RNG _ _ _ MS2 (mstepsF_trans s6a_segs RNG _ _ _ MS3 MS4))|].
    unfold lxA_leave_post.
    split.
    { split; [intros x Hx; apply wbytes_grows, wbytes_grows, Hx|].
      intros x X1 X2 X3 X4 X5 X6 X7 X8. subst M' M1.
      rewrite !wbytes_inside; rewrite ?length_Z_to_le_bytes; try reflexivity; unfold IB_CSTK, IB_SAVE, IB_NFR in *; lia. }
    split.
    { subst M'. pose proof (ibmem_cslot v _ I M (CSP - 8) (Z_to_le_bytes 8 (bv_unsigned (zw ra))) C HM
                              ltac:(unfold IB_CSTK; lia) ltac:(rewrite length_Z_to_le_bytes; cbn; lia)) as HM1.
      exact (ibmem_null v (bset_w bx w) I M1 Z_BUF_ERROR C HM1). }
    split.
    { unfold IBFIX.
      repeat (split; [rewrite FR4, FR3, FR2 by reflexivity; assumption|]). exact R4_22. }
    split.
    { unfold IBVARSL. cbn [set_ret null_in w_r wset_r wset_c irset_ret irset_have irset_next ir_have]. exact R4_21. }
    split.
    { subst M' M1. cbn [set_ret null_in w_r wset_r wset_c irset_ret irset_have irset_next ir_left].
      apply cell_write_other; [apply cell_write_other; [exact CL | ..] | ..];
        rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ]; lia. }
    cbn [set_ret null_in w_r wset_r wset_c irset_ret irset_have irset_next ir_ret]. unfold Z_BUF_ERROR, Z_STREAM_END.
    split; [exact R4_19 | exact R4_24].
  Qed.

  (* at ds_E (zlib 1.4): the state after DROPBITS; here's val, op and op & 64 in a4 / a3 / a1, s10 = the in() pointer,
     s3 = left, s4 = the shadow address of state->mode, s6 = strm (IBFIX) *)
  Definition dsE_post (b : ibst) (I0 : Z) (h : Z) (w3 : iw) (M : word -> option byte) (R1 : bvmap 5 word)
             (M1 : word -> option byte) : Prop :=
    ib_mframe v M M1 /\ agree_out [(NF + 32, 8)] M M1 /\ IBMEM v (bset_w b w3) I0 M1 /\ IBFIX v R1 /\ IBVARS3S w3 R1
    /\ getr R1 14 = zw (code_val h) /\ getr R1 13 = zw (code_op h) /\ getr R1 11 = zw (Z.land (code_op h) 64)
    /\ getr R1 26 = zw AddrA.f_ib_in /\ getr R1 19 = zw (ir_left (w_r w3))
    /\ getr R1 20 = zw ((S + 108) / 2 ^ 3 + 2147450880)
    /\ cell s6a_segs M1 (FA + 392) 8 (ir_left (w_r w3))
    /\ w_s w3 = w_s (b_w b) /\ w_c w3 = w_c (b_w b)
    /\ ir_put (w_r w3) = ir_put (w_r (b_w b)) /\ ir_left (w_r w3) = ir_left (w_r (b_w b))
    /\ 0 <= ir_hold (w_r w3) < 2 ^ ir_bits (w_r w3) /\ 0 <= ir_bits (w_r w3) < 64
    /\ (forall j, 0 <= j < ir_have (w_r w3) -> 0 <= arr_get (ic_input (w_c w3)) (ir_next (w_r w3) + j) < 256)
    /\ is_linkop (code_op h) = false /\ term_ok DISTS 15 h = true.

  Lemma ds_sym : forall (b : ibst) (I0 : Z) (R : bvmap 5 word) (M : word -> option byte) (ext : Z),
    IBMEM v b I0 M -> IBFIXL v R -> IBVARS3S (b_w b) R -> getr R 24 = zw (S + 140) ->
    getr R 20 = zw ((S + 108) / 2 ^ 3 + 2147450880) -> is_mode (w_s (b_w b)) = LEN ->
    cell s6a_segs M (FA + 392) 8 (ir_left (w_r (b_w b))) -> 0 <= ir_left (w_r (b_w b)) < 2 ^ 31 ->
    tab_ok DISTS (cat (is_codes (w_s (b_w b))) (is_distcode (w_s (b_w b)))) (is_distbits (w_s (b_w b))) ext = true ->
    ext <= cext (is_distcode (w_s (b_w b))) -> ib_cofs (is_distcode (w_s (b_w b))) ->
    0 <= ir_hold (w_r (b_w b)) < 2 ^ ir_bits (w_r (b_w b)) -> 0 <= ir_bits (w_r (b_w b)) < 64 ->
    (forall j, 0 <= j < ir_have (w_r (b_w b)) ->
               0 <= arr_get (ic_input (w_c (b_w b))) (ir_next (w_r (b_w b)) + j) < 256) ->
    snd (ZArmsGen.ib_in (b_i b)) = [] -> zlength (snd (b_i b)) < 2 ^ 31 ->
    (exists w1 R1 M1, dist_rest (b_w b) = ALeave w1
       /\ mstepsF s6a_segs RNG (mkst R (zw dist_S) M s6a_rom) (mkst R1 (zw pcb_leave) M1 s6a_rom)
       /\ lxA_leave_post v b w1 M R1 M1)
    \/ (exists h w3 R1 M1, dist_rest (b_w b) = dist_tail h w3
       /\ mstepsF s6a_segs RNG (mkst R (zw dist_S) M s6a_rom) (mkst R1 (zw ds_E) M1 s6a_rom)
       /\ dsE_post b I0 h w3 M R1 M1).
  Proof using C FP.
    intros b I0 R M ext HM HF HV G24 GS4 Hm C400 Hlf T Hext Hcofs Hh Hb Hin Hn Hz.
    pose proof (bx_sp v C) as (Csp1 & Csp2 & Csp3 & Csp4). pose proof (bx_S v C) as (CS1 & CS2 & CS3).
    pose proof (bx_NF v C) as (CNF1 & CNF2 & CNF3). pose proof (bx_CP v C) as (CC1 & CC2 & CC3).
    pose proof (bx_ZP v C) as (CZ1 & CZ2 & CZ3).
    pose proof (bx_am v C) as (Am_C & Am_F & Am_N & Am_Z & Am_S & _).
    pose proof (fa_of_bounds (bc_sp v)) as (Fa1 & Fa2). pose proof (bx_d_fN v C) as DfN.
    unfold IB_SAVE, IB_NFR in *.
    assert (S47 : S + 7176 <= 2 ^ 47) by (clear - Am_S; unfold amem_rng, SHB, HIGHMEM_LO in Am_S; lia).
    assert (BS4 : 0 <= (S + 108) / 2 ^ 3 + 2147450880 < 2 ^ 64)
      by (assert (0 <= (S + 108) / 2 ^ 3 < 2 ^ 57)
            by (split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]); lia).
    pose proof (ds_first v C RNG FP b I0 R M ext HM HF HV G24 Hm C400 T Hext Hcofs Hh Hb Hin) as L1.
    destruct (DECODE1 (is_distcode (w_s (b_w b))) (is_distbits (w_s (b_w b))) (b_w b)) as [h1 w1 | w1 | rc w1] eqn:E1;
      [| | contradiction].
    2:{ (* no input at the first level *)
      left. destruct L1 as (R1 & M1 & MS1 & MF1 & AO1 & HM1 & HF1 & Hz1 & Q400 & Q10 & Q11 & Q1).
      destruct (ib_in_null_at2 v C RNG FP ds_R b w1 I0 R1 M1 ds_R_ret (ds_ret_null RNG) HM1 HF1 Hz1 Q400 Q10 Q11 Q1 Hn Hz)
        as (R2 & M2 & MS2 & MF2 & HM2 & HF2 & HL2 & Q400' & Q22 & Q19).
      exists w1, R2, M2. split; [exact (rest_leave1 (b_w b) w1 E1)|].
      split; [exact (mstepsF_trans s6a_segs RNG _ _ _ MS1 MS2)|].
      split; [exact (ib_mframe_trans v _ _ _ MF1 MF2)|].
      split; [exact HM2|]. split; [exact HF2|]. split; [exact HL2|]. split; [exact Q400'|].
      split; [exact Q22 | exact Q19]. }
    destruct L1 as (R1 & M1 & MS1 & MF1 & AO1 & HM1 & HF1 & HV1 & Q22 & Q25 & Q10 & Q19 & QS1 & Q400 & Es & Ec & Ep & El
                    & Hh1 & Hb1 & Eh1 & Hcb1 & Hin1).
    pose proof HV1 as (V26' & V18' & V21'). pose proof HF1 as (F2' & F8' & F9' & F23' & F24' & F3' & F4').
    pose proof (tab1_facts DISTS _ _ ext (ir_hold (w_r w1)) T ltac:(lia)) as X1. cbv zeta in X1.
    rewrite <- Eh1 in X1. destruct X1 as (Ix1 & Rdb1 & Bcb1 & Cases).
    assert (Hh64' : 0 <= ir_hold (w_r w1) < 2 ^ 64)
      by (assert (2 ^ ir_bits (w_r w1) <= 2 ^ 64) by (apply Z.pow_le_mono_r; lia); lia).
    pose proof (code_bits_range h1) as Rb1. pose proof (code_val_range h1) as Rv1. pose proof (code_op_range h1) as Ro1.
    pose proof (bm_fr _ _ _ _ HM1) as Hfr1. pose proof (bm_sh _ _ _ _ HM1) as (_ & _ & ZS1 & _).
    cbn [b_w bset_w] in HM1 |- *.
    assert (Hcofs1 : ib_cofs (is_distcode (w_s w1))) by (rewrite Es; exact Hcofs).
    assert (Hm1 : is_mode (w_s w1) = LEN) by (rewrite Es; exact Hm).
    destruct (bm_tabs _ _ _ _ HM1 Hm1) as (_ & C112S & _ & _ & _). cbn [b_w bset_w] in C112S. rewrite Es in C112S.
    destruct (iba_tab_cells v C (w_s w1) M1 _ (bm_rod _ _ _ _ HM1) (bm_arrs _ _ _ _ HM1) Hcofs1) as (TAB1 & _ & TA0 & TAn).
    destruct (iba_tab_sh v C RNG M1 _ FP (bm_sh _ _ _ _ HM1) Hcofs1 ltac:(rewrite Es; lia)) as (AmA & ZA & RA & RAsh).
    rewrite Es in TAB1, TA0, TAn, AmA, ZA, RA, RAsh.
    destruct (Z.eqb_spec (Z.land (code_op h1) 240) 0) as [L|L].
    - (* ===== a link (op <= 15): the second level ===== *)
      pose proof (link_op_lt16 h1 L) as L16.
      destruct Cases as [(Cop & TM) | (Op1 & Ob & SUB)].
      { exfalso. apply term_ok_DISTS in TM. destruct TM as (_ & [(O & _) | (O & _)]); [lia | exact (land64_240 _ O L)]. }
      assert (L2b : forall h', 0 <= h' ->
                      0 <= ls_idx2 h1 h' < cext (is_distcode (w_s (b_w b)))
                      /\ code_bits h1 + code_bits (cat (is_codes (w_s (b_w b))) (is_distcode (w_s (b_w b))) (ls_idx2 h1 h'))
                         <= 15).
      { intros h' Hh'. destruct (SUB h' Hh') as (J1 & _ & J3). pose proof (term_ok_bits _ _ _ J3). lia. }
      pose proof (ds_second v C RNG FP (bset_w b w1) I0 R1 M1 h1 (BITSv (ir_hold (w_r w1)) (is_distbits (w_s (b_w b))))
                    HM1 HF1 HV1 Q22 ltac:(cbn [b_w bset_w]; rewrite Es; exact Q10) Q19
                    ltac:(rewrite QS1; exact GS4) Q400
                    ltac:(cbn [b_w bset_w]; rewrite El; exact Hlf)
                    ltac:(cbn [b_w bset_w]; exact Hm1) ltac:(cbn [b_w bset_w]; exact Hcofs1)
                    ltac:(cbn [b_w bset_w]; rewrite Es; exact Eh1) ltac:(cbn [b_w bset_w]; rewrite Es; lia)
                    ltac:(lia) ltac:(lia) ltac:(cbn [b_w bset_w]; rewrite Es; exact L2b) Hh1
                    ltac:(cbn [b_w bset_w]; lia) Hin1) as L2.
      cbn [b_w bset_w] in L2. rewrite Es in L2.
      destruct (DECODE2 (is_distcode (w_s (b_w b))) h1 w1) as [h2 w2 | w2 | rc w2] eqn:E2; [| | contradiction].
      2:{ (* no input at the second level *)
        left. destruct L2 as (R2 & M2 & MS2 & MF2 & AO2 & HM2 & HF2 & Hz2 & Q400' & Q10' & Q11 & Q1).
        destruct (ib_in_null_at2w ds_R2 b w2 I0 R2 M2 ds_R2_ret (ds_ret2_null RNG) HM2 HF2 Hz2 Q400' Q10' Q11 Q1 Hn Hz)
          as (R3 & M3 & MS3 & P3).
        exists w2, R3, M3. split; [exact (rest_leave2 (b_w b) h1 w1 w2 E1 L E2)|].
        split; [exact (mstepsF_trans s6a_segs RNG _ _ _ MS1 (mstepsF_trans s6a_segs RNG _ _ _ MS2 MS3))|].
        destruct P3 as (P1 & Pr). split; [exact (ib_mframe_trans v _ _ _ MF1 (ib_mframe_trans v _ _ _ MF2 P1)) | exact Pr]. }
      right.
      destruct L2 as (R2 & M2 & MS2 & MF2 & AO2 & HM2 & HF2 & HV2 & Q19' & QS2 & Q10' & Q12' & Q400' & Es2 & Ec2 & Ep2
                      & El2
                      & Hh2 & Hb2 & Eh2 & Hcb2 & Hin2).
      destruct (SUB (ir_hold (w_r w2)) ltac:(lia)) as (_ & NL2 & TM2). rewrite <- Eh2 in NL2, TM2.
      pose proof (code_bits_range h2) as Rb2. pose proof (code_val_range h2) as Rv2. pose proof (code_op_range h2) as Ro2.
      destruct (L2b (ir_hold (w_r w2)) ltac:(lia)) as (Ix2 & Bs2).
      pose proof HV2 as (V26'' & V18'' & V21''). pose proof HF2 as (F2'' & F8'' & F9'' & F23'' & F24'' & F3'' & F4'').
      cbn [b_w bset_w] in HM2.
      assert (Hh64'' : 0 <= ir_hold (w_r w2) < 2 ^ 64)
        by (assert (2 ^ ir_bits (w_r w2) <= 2 ^ 64) by (apply Z.pow_le_mono_r; lia); lia).
      assert (Hcofs2 : ib_cofs (is_distcode (w_s w2))) by (rewrite Es2; exact Hcofs).
      destruct (iba_tab_cells v C (w_s w2) M2 _ (bm_rod _ _ _ _ HM2) (bm_arrs _ _ _ _ HM2) Hcofs2) as (TAB2 & _ & _ & _).
      destruct (iba_tab_sh v C RNG M2 _ FP (bm_sh _ _ _ _ HM2) Hcofs2 ltac:(rewrite Es2; lia)) as (_ & ZA2 & _ & _).
      rewrite Es2 in TAB2, ZA2.
      destruct (ds_end2 M2 R2 FA (ib_codeptr v (is_distcode (w_s (b_w b)))) (cext (is_distcode (w_s (b_w b))))
                  (ls_idx2 h1 (ir_hold (w_r w2))) (code_bits h1) (ir_hold (w_r w2)) (ir_bits (w_r w2)) (bc_ZP v)
                  ((S + 108) / 2 ^ 3 + 2147450880) (ir_left (w_r w2)) (cat (is_codes (w_s (b_w b))) (is_distcode (w_s (b_w b)))) RNG
                  F9'' Q10' ltac:(rewrite <- Eh2; exact Q12') Q19' V26'' V18'' F24'' QS2 ltac:(lia) TA0 TAn
                  Ix2 Hh64'' ltac:(lia) ltac:(rewrite <- Eh2; lia) ltac:(lia) BS4 ltac:(rewrite El2, El; lia)
                  AmA ZA2 TAB2 ltac:(fsl (bm_fr _ _ _ _ HM2)) Q400' ltac:(fsl (bm_fr _ _ _ _ HM2))
                  (fp_frame472 v RNG FP C) RA RAsh)
        as (R3 & MS3 & R3_26 & R3_18 & R3_14 & R3_13 & R3_11 & R3_ZP & R3_lf & R3_in & R3_S4 & FR3).
      rewrite <- Eh2 in R3_14, R3_13, R3_11.
      set (w3 := lsym_drop (code_bits h2) (lsym_drop (code_bits h1) w2)).
      exists h2, w3, R3, M2.
      split; [exact (rest_link (b_w b) h1 w1 h2 w2 E1 L E2)|].
      split; [exact (mstepsF_trans s6a_segs RNG _ _ _ MS1 (mstepsF_trans s6a_segs RNG _ _ _ MS2 MS3))|].
      unfold dsE_post.
      split; [exact (ib_mframe_trans v _ _ _ MF1 MF2)|].
      split; [exact (agree_out_trans _ _ _ _ AO1 AO2)|].
      split; [exact (ibmem_drop b _ _ I0 M2 (ibmem_drop b w2 _ I0 M2 HM2))|].
      split; [unfold IBFIX; rewrite !FR3 by reflexivity;
              split; [exact F2''|]; split; [exact F8''|]; split; [exact F9''|]; split; [exact F23''|];
              split; [exact F24''|]; split; [exact F3''|]; split; [exact F4'' | exact R3_ZP]|].
      split.
      { unfold IBVARS3S, w3, lsym_drop. cbn [w_r wset_r irset_bits irset_hold ir_hold ir_bits ir_have].
        rewrite !Z.shiftr_div_pow2 by lia.
        rewrite (wrap32_id (ir_bits (w_r w2) - code_bits h1)) by lia.
        rewrite (wrap32_id (ir_bits (w_r w2) - code_bits h1 - code_bits h2)) by lia.
        split; [rewrite <- Eh2 in R3_26; exact R3_26|]. split; [rewrite <- Eh2 in R3_18; exact R3_18|].
        rewrite FR3 by reflexivity. exact V21''. }
      split; [exact R3_14|]. split; [exact R3_13|]. split; [exact R3_11|]. split; [exact R3_in|].
      split; [exact R3_lf|]. split; [exact R3_S4|]. split; [exact Q400'|].
      split; [unfold w3, lsym_drop; cbn [w_s wset_r]; rewrite Es2; reflexivity|].
      split; [unfold w3, lsym_drop; cbn [w_c wset_r]; rewrite Ec2, Ec; reflexivity|].
      split; [unfold w3, lsym_drop; cbn [w_r wset_r irset_bits irset_hold ir_put]; rewrite Ep2, Ep; reflexivity|].
      split; [unfold w3, lsym_drop; cbn [w_r wset_r irset_bits irset_hold ir_left]; rewrite El2, El; reflexivity|].
      split.
      { unfold w3, lsym_drop. cbn [w_r wset_r irset_bits irset_hold ir_hold ir_bits].
        rewrite !Z.shiftr_div_pow2 by lia.
        rewrite (wrap32_id (ir_bits (w_r w2) - code_bits h1)) by lia.
        rewrite (wrap32_id (ir_bits (w_r w2) - code_bits h1 - code_bits h2)) by lia.
        rewrite Z.div_div by (first [lia | apply Z.pow_pos_nonneg; lia]). rewrite <- Z.pow_add_r by lia.
        replace (ir_bits (w_r w2) - code_bits h1 - code_bits h2) with (ir_bits (w_r w2) - (code_bits h1 + code_bits h2))
          by lia.
        apply (IbA_LenSym5p.drop_lt _ _ _ Hh2). lia. }
      split.
      { unfold w3, lsym_drop. cbn [w_r wset_r irset_bits irset_hold ir_bits].
        rewrite (wrap32_id (ir_bits (w_r w2) - code_bits h1)) by lia.
        rewrite (wrap32_id (ir_bits (w_r w2) - code_bits h1 - code_bits h2)) by lia. lia. }
      split; [unfold w3, lsym_drop; cbn [w_r w_c wset_r irset_bits irset_hold ir_have ir_next]; exact Hin2|].
      split; [exact NL2 | apply (IbA_LenSym5p.term_ok_mono _ (15 - is_distbits (w_s (b_w b)))); [lia | exact TM2]].
    - (* ===== not a link (op >= 16) ===== *)
      assert (Lop : 16 <= code_op h1).
      { destruct (Z_lt_le_dec (code_op h1) 16) as [Lt|Ge]; [|exact Ge].
        exfalso. apply L. apply land240_small. lia. }
      destruct Cases as [(_ & TM1) | (Op1 & _)]; [|exfalso; lia].
      right.
      destruct (ds_term M1 R1 FA S (ib_codeptr v (is_distcode (w_s (b_w b)))) (cext (is_distcode (w_s (b_w b))))
                  (BITSv (ir_hold (w_r w1)) (is_distbits (w_s (b_w b)))) (ir_hold (w_r w1)) (ir_bits (w_r w1)) (bc_ZP v)
                  ((S + 108) / 2 ^ 3 + 2147450880) (ir_left (w_r w1)) (cat (is_codes (w_s (b_w b))) (is_distcode (w_s (b_w b)))) RNG
                  F9' Q10 ltac:(rewrite <- Eh1; exact Q19) V26' V18' F24' ltac:(rewrite QS1; exact GS4) Q22
                  ltac:(lia) ltac:(lia) TA0 TAn ltac:(lia)
                  Hh64' ltac:(rewrite <- Eh1; lia) ltac:(lia) BS4 ltac:(rewrite El; lia) Am_S AmA ZS1 ZA TAB1
                  ltac:(fsl Hfr1) ltac:(fsl Hfr1) Q400 ltac:(fsl Hfr1) C112S
                  (fp_frame472 v RNG FP C) (fp_S v RNG FP) (fp_shS v RNG FP C) RA RAsh ltac:(rewrite <- Eh1; exact Lop))
        as (R2 & MS2 & R2_26 & R2_18 & R2_14 & R2_13 & R2_11 & R2_in & R2_ZP & R2_lf & FR2).
      rewrite <- Eh1 in R2_26, R2_18, R2_14, R2_13, R2_11.
      exists h1, (lsym_drop (code_bits h1) w1), R2, M1.
      split; [exact (rest_term (b_w b) h1 w1 E1 L)|].
      split; [exact (mstepsF_trans s6a_segs RNG _ _ _ MS1 MS2)|].
      unfold dsE_post.
      split; [exact MF1|]. split; [exact AO1|].
      split; [exact (ibmem_drop b w1 _ I0 M1 HM1)|].
      split; [unfold IBFIX; rewrite !FR2 by reflexivity;
              split; [exact F2'|]; split; [exact F8'|]; split; [exact F9'|]; split; [exact F23'|];
              split; [exact F24'|]; split; [exact F3'|]; split; [exact F4' | exact R2_ZP]|].
      split.
      { unfold IBVARS3S. cbn [lsym_drop w_r wset_r irset_bits irset_hold ir_hold ir_bits ir_have].
        rewrite Z.shiftr_div_pow2 by lia. rewrite wrap32_id by lia.
        split; [exact R2_26|]. split; [exact R2_18|]. rewrite FR2 by reflexivity. exact V21'. }
      split; [exact R2_14|]. split; [exact R2_13|]. split; [exact R2_11|]. split; [exact R2_in|].
      split; [exact R2_lf|]. split; [rewrite FR2, QS1 by reflexivity; exact GS4|]. split; [exact Q400|].
      split; [cbn [lsym_drop w_s wset_r]; exact Es|].
      split; [cbn [lsym_drop w_c wset_r]; exact Ec|].
      split; [cbn [lsym_drop w_r wset_r irset_bits irset_hold ir_put]; exact Ep|].
      split; [cbn [lsym_drop w_r wset_r irset_bits irset_hold ir_left]; exact El|].
      cbn [lsym_drop w_r w_c w_s wset_r irset_bits irset_hold ir_hold ir_bits ir_have ir_next].
      rewrite Z.shiftr_div_pow2 by lia. rewrite wrap32_id by lia.
      split; [exact (IbA_LenSym5p.drop_lt _ _ _ Hh1 (conj (proj1 (code_bits_range h1)) Hcb1))|].
      split; [lia|]. split; [exact Hin1|].
      split; [apply is_linkop_false; lia|].
      apply (IbA_LenSym5p.term_ok_mono _ (is_distbits (w_s (b_w b)))); [lia | exact TM1].
  Qed.
End Sym.
End FXG.
