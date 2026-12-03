(* ZIB_A, arm group LEN (g-residue,           ): LEN's slow symbol, whole, over the walk's relation on the dsl ASan
   image (the twin of                         ): from LEN's entry, the model's back_lsym_am against the machine. A
   symbol ends at the op dispatch ls_E (+0x1974: state->length = here.val, frame 344 = length's shadow address, s9 =
   here.val, a0 = here.op, s6 = left; IBFIX there); a dry input ends at inf_leave, in() having nothing left to give
   (IbIn6a.ib_in_null_at). The first level is IbA_LenSym5a.ls_first; a terminal is IbA_LenSym2a.ls_term; a link is
   IbA_LenSym6a.ls_second, then IbA_LenSym2c.ls_end2.
   zlib 1.4 (unit-d           ): ls_E = + 0x1928 with a0 = here.op, s10 = here.val, s3 = left, s4 = &length's shadow
   byte; IBFIXL / IBVARS3S there (s6 and a2 are reloaded by the dispatch from frames 264 / 296); the one store is
   length = here.val (IbWin6a.ibmem_lenst); LEN's spills stay in frames 240 ((S + 108) >> 3) and 296 (W + put). A dry
   input goes through the stub + 0x2750 (IbIn6a.ib_in_null_at2). The arm takes put's bound (for frame 296). *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6BP Require IbA_LenSym5p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbCtx6a IbLib6a IbMem6a IbIn6a IbWin6a IbFp6a IbA_Sto6a IbFscr6a IbA_DistPre IbA_LenTaba IbA_LenFast2a IbA_LenSym1a IbA_LenSym1c IbA_LenSym2a IbA_LenSym2b IbA_LenSym2c IbA_LenSym2d IbA_LenSym5a IbA_LenSym6a.
Import ListNotations.
Local Open Scope Z_scope.
#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Local Ltac fsl Hfr :=
  apply (ib_fslot _ _); [exact Hfr | unfold ib_fslots; cbn [In]; repeat (first [left; reflexivity | right])].

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.
Section Sym.
  Variable v : ibcv.
  Hypothesis C : ibctx v.
  Variable RNG : footprint.
  Hypothesis FP : IBFP v RNG.
  Local Abbreviation S := (bc_S v). Local Abbreviation FA := (fa_of (bc_sp v)).
  Local Abbreviation NF := (bc_NF v). Local Abbreviation CP := (bc_CP v).

  (* the symbol's end: what ls_E has (zlib 1.4) *)
  Definition lsE_post (b : ibst) (here : Z) (w1 : iw) (I0 : Z) (M M1 : word -> option byte) (R1 : bvmap 5 word) : Prop :=
    ib_mframe v M M1 /\ IBMEM v (bset_w b w1) I0 M1 /\ IBFIXL v R1 /\ IBVARS3S w1 R1
    /\ getr R1 26 = zw (code_val here) /\ getr R1 10 = zw (code_op here) /\ getr R1 19 = zw (ir_left (w_r w1))
    /\ getr R1 20 = zw ((S + 108) / 2 ^ 3 + 2147450880)
    /\ cell s6a_segs M1 (S + 108) 4 (code_val here)
    /\ cell s6a_segs M1 (FA + 392) 8 (ir_left (w_r w1)) /\ cell s6a_segs M1 (FA + 240) 8 (Z.shiftr (S + 108) 3)
    /\ cell s6a_segs M1 (FA + 296) 8 (bc_W v + ir_put (w_r w1))
    /\ w_s w1 = iset_length (w_s (b_w b)) (code_val here) /\ w_c w1 = w_c (b_w b)
    /\ ir_put (w_r w1) = ir_put (w_r (b_w b)) /\ ir_left (w_r w1) = ir_left (w_r (b_w b))
    /\ 0 <= ir_hold (w_r w1) < 2 ^ ir_bits (w_r w1) /\ 0 <= ir_bits (w_r w1) < 64
    /\ (forall j, 0 <= j < ir_have (w_r w1) -> 0 <= arr_get (ic_input (w_c w1)) (ir_next (w_r w1) + j) < 256)
    /\ is_linkop (code_op here) = false /\ term_ok LENS 15 here = true.

  (* lt_mem's store keeps IBMEM for the state with length = val (zlib 1.4: one store; 1.3.1 also wrote frame 344) *)
  Lemma lt_ibmem : forall (b : ibst) (w' : iw) (I0 : Z) (M : word -> option byte) (val : Z),
    IBMEM v b I0 M -> w_s w' = iset_length (w_s (b_w b)) val ->
    ir_put (w_r w') = ir_put (w_r (b_w b)) -> ir_next (w_r w') = ir_next (w_r (b_w b)) ->
    ir_have (w_r w') = ir_have (w_r (b_w b)) -> ic_input (w_c w') = ic_input (w_c (b_w b)) ->
    IBMEM v (bset_w b w') I0 (wbytes M (zw (S + 108)) (Z_to_le_bytes 4 val)).
  Proof using C.
    intros b w' I0 M val HM E1 E2 E3 E4 E5.
    exact (ibmem_lenst v C b w' I0 M val HM E1 E2 E3 E4 E5).
  Qed.

  Lemma ls_sym : forall (b : ibst) (I0 : Z) (R : bvmap 5 word) (M : word -> option byte) (ext : Z),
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
    snd (ZArmsGen.ib_in (b_i b)) = [] -> zlength (snd (b_i b)) < 2 ^ 31 ->
    0 <= ir_put (w_r (b_w b)) <= bc_WN v ->
    match back_lsym_am (b_w b) with
    | ARun here w1 => exists R1 M1,
        mstepsF s6a_segs RNG (mkst R (zw (pcb_arm LEN)) M s6a_rom) (mkst R1 (zw OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA.IbA_DistPre.ls_E) M1 s6a_rom)
        /\ lsE_post b here w1 I0 M M1 R1
    (* zlib 1.4, "IBFIX set": the refusal stub + 0x2750 reloads s6 = strm (IbIn6a.ib_in_null_at2) *)
    | ALeave w1 => exists R1 M1,
        mstepsF s6a_segs RNG (mkst R (zw (pcb_arm LEN)) M s6a_rom) (mkst R1 (zw pcb_leave) M1 s6a_rom)
        /\ ib_mframe v M M1 /\ IBMEM v (mkB (set_ret (null_in w1) Z_BUF_ERROR) (b_i b) (b_o b)) 0 M1 /\ IBFIX v R1
        /\ IBVARSL v (set_ret (null_in w1) Z_BUF_ERROR) R1
        /\ cell s6a_segs M1 (FA + 392) 8 (ir_left (w_r (set_ret (null_in w1) Z_BUF_ERROR)))
        /\ getr R1 19 = zw (ir_ret (w_r (set_ret (null_in w1) Z_BUF_ERROR)))
        /\ getr R1 24 = zw (if ir_ret (w_r (set_ret (null_in w1) Z_BUF_ERROR)) =? Z_STREAM_END then Z_BUF_ERROR
                            else ir_ret (w_r (set_ret (null_in w1) Z_BUF_ERROR)))
    | ARet _ _ => False
    end.
  Proof using C FP.
    intros b I0 R M ext HM HF0 H25 HV Hm C400 Hslow Hlf T Hext Hcofs Hh Hb Hin Hn Hz Hput.
    pose proof (bx_sp v C) as (Csp1 & Csp2 & Csp3 & Csp4). pose proof (bx_S v C) as (CS1 & CS2 & CS3).
    pose proof (bx_NF v C) as (CNF1 & CNF2 & CNF3).
    pose proof (bx_W v C) as (CW1 & CW2 & CW3).
    pose proof (bx_am v C) as (Am_C & Am_F & Am_N & Am_Z & Am_S & _).
    pose proof (fa_of_bounds (bc_sp v)) as (Fa1 & Fa2). pose proof (bx_d_fN v C) as DfN.
    unfold IB_SAVE, IB_NFR in *.
    assert (S47 : S + 7176 <= 2 ^ 47) by (clear - Am_S; unfold amem_rng, SHB, HIGHMEM_LO in Am_S; lia).
    assert (AmF : amem_rng FA 472) by (clear - Am_F Fa1 Fa2; unfold amem_rng in *; lia).
    assert (DSF : S + 7176 <= FA \/ FA + 472 <= S)
      by (assert (P : forall x, S <= x < S + 7176 -> ~ (FA <= x < FA + (bc_sp v - FA)))
            by (intros x Hx; pose proof (proj1 (proj2 (bx_d_sS v C x Hx))) as H; lia);
          pose proof (ptw_iv S 7176 FA (bc_sp v - FA) ltac:(lia) ltac:(lia) P); lia).
    pose proof (ls_first v C RNG FP b I0 R M ext HM HF0 H25 HV Hm C400 Hslow Hlf T Hext Hcofs Hh Hb Hin Hput) as L1.
    destruct (DECODE1 (is_lencode (w_s (b_w b))) (is_lenbits (w_s (b_w b))) (b_w b)) as [h1 w1 | w1 | rc w1] eqn:E1;
      [| | contradiction].
    2:{ (* no input at the first level *)
      rewrite (lsym_leave1 (b_w b) w1 E1).
      destruct L1 as (R1 & M1 & MS1 & MF1 & AO1 & HM1 & HF1 & Hz1 & Q400 & Q240 & Q296 & Q10 & Q11 & Q1).
      destruct (ib_in_null_at2 v C RNG FP ls_R b w1 I0 R1 M1 ls_R_ret (ls_ret_null RNG) HM1 HF1 Hz1 Q400 Q10 Q11 Q1
                  Hn Hz)
        as (R2 & M2 & MS2 & MF2 & HM2 & HF2 & HL2 & Q400' & Q22 & Q19).
      exists R2, M2. split; [exact (mstepsF_trans s6a_segs RNG _ _ _ MS1 MS2)|].
      split; [exact (ib_mframe_trans v _ _ _ MF1 MF2)|].
      split; [exact HM2|]. split; [exact HF2|]. split; [exact HL2|]. split; [exact Q400'|].
      split; [exact Q22 | exact Q19]. }
    destruct L1 as (R1 & M1 & MS1 & MF1 & AO1 & HM1 & HF1 & HV1 & Q19 & Q26 & Q10 & Q24 & C240 & C296 & C400a & Es
                    & Ec & Ep & El & Hh1 & Hb1 & Eh1 & Hcb1 & Hin1).
    pose proof HV1 as (V27' & V18' & V21'). pose proof HF1 as (F2' & F8' & F9' & F23' & F25' & F3' & F4').
    pose proof (tab1_facts LENS _ _ ext (ir_hold (w_r w1)) T ltac:(lia)) as X1. cbv zeta in X1.
    rewrite <- Eh1 in X1. destruct X1 as (Ix1 & Rlb1 & Bcb1 & Cases).
    assert (Hh64' : 0 <= ir_hold (w_r w1) < 2 ^ 64)
      by (assert (2 ^ ir_bits (w_r w1) <= 2 ^ 64) by (apply Z.pow_le_mono_r; lia); lia).
    pose proof (code_bits_range h1) as Rb1. pose proof (code_val_range h1) as Rv1. pose proof (code_op_range h1) as Ro1.
    pose proof (bm_fr _ _ _ _ HM1) as Hfr1. pose proof (bm_sh _ _ _ _ HM1) as (_ & _ & ZS1 & _).
    cbn [b_w bset_w] in HM1 |- *.
    assert (Hcofs1 : ib_cofs (is_lencode (w_s w1))) by (rewrite Es; exact Hcofs).
    assert (Hm1 : is_mode (w_s w1) = LEN) by (rewrite Es; exact Hm).
    destruct (iba_tab_cells v C (w_s w1) M1 _ (bm_rod _ _ _ _ HM1) (bm_arrs _ _ _ _ HM1) Hcofs1) as (TAB1 & _ & TA0 & TAn).
    destruct (iba_tab_sh v C RNG M1 _ FP (bm_sh _ _ _ _ HM1) Hcofs1 ltac:(rewrite Es; lia)) as (AmA & ZA & RA & RAsh).
    rewrite Es in TAB1, TA0, TAn, AmA, ZA, RA, RAsh.
    assert (DAF : ib_codeptr v (is_lencode (w_s (b_w b))) + 4 * cext (is_lencode (w_s (b_w b))) <= FA
                  \/ FA + 472 <= ib_codeptr v (is_lencode (w_s (b_w b))))
      by (clear - DSF Hcofs CS1 Fa1 Csp1; destruct (is_lencode (w_s (b_w b))) as [o| |];
          cbn [ib_codeptr cext ib_cofs] in *; unfold IB_LENFIX, IB_DISTFIX in *; lia).
    assert (W92 : forall x : word, S + 108 <= bv_unsigned x < S + 112 -> M1 x <> None)
      by (intros x Hx; apply (bm_map_S _ _ _ _ HM1); lia).
    destruct (lsym_islink h1) eqn:L.
    - (* ===== a link: the second level ===== *)
      apply IbA_LenSym5p.lsym_islink_iff in L as Lop.
      destruct Cases as [(Cop & _) | (Op1 & Ob & SUB)]; [exfalso; lia|].
      assert (L2b : forall h', 0 <= h' ->
                      0 <= ls_idx2 h1 h' < cext (is_lencode (w_s (b_w b)))
                      /\ code_bits h1 + code_bits (cat (is_codes (w_s (b_w b))) (is_lencode (w_s (b_w b))) (ls_idx2 h1 h'))
                         <= 15).
      { intros h' Hh'. destruct (SUB h' Hh') as (J1 & _ & J3). pose proof (term_ok_bits _ _ _ J3). lia. }
      pose proof (ls_second v C RNG FP (bset_w b w1) I0 R1 M1 h1 (BITSv (ir_hold (w_r w1)) (is_lenbits (w_s (b_w b))))
                    HM1 HF1 HV1 Q19 ltac:(cbn [b_w bset_w]; rewrite Es; exact Q10) Q24 C400a
                    ltac:(cbn [b_w bset_w]; exact Hm1) ltac:(cbn [b_w bset_w]; exact Hcofs1)
                    ltac:(cbn [b_w bset_w]; rewrite Es; exact Eh1) ltac:(cbn [b_w bset_w]; rewrite Es; lia)
                    ltac:(lia) ltac:(lia) ltac:(cbn [b_w bset_w]; rewrite Es; exact L2b) Hh1
                    ltac:(cbn [b_w bset_w]; lia) Hin1) as L2.
      cbn [b_w bset_w] in L2. rewrite Es in L2.
      destruct (DECODE2 (is_lencode (w_s (b_w b))) h1 w1) as [h2 w2 | w2 | rc w2] eqn:E2; [| | contradiction].
      2:{ (* no input at the second level *)
        rewrite (lsym_leave2 (b_w b) h1 w1 w2 E1 L E2).
        destruct L2 as (R2 & M2 & MS2 & MF2 & HM2 & HF2 & Hz2 & Q400 & Q10' & Q11 & Q1).
        destruct (ib_in_null_at2 v C RNG FP OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA.IbA_LenSym2d.ls_R2 b w2 I0 R2 M2 ls_R2_ret (ls_ret2_null RNG) HM2 HF2 Hz2 Q400 Q10' Q11
                    Q1 Hn Hz)
          as (R3 & M3 & MS3 & MF3 & HM3 & HF3 & HL3 & Q400' & Q22' & Q19').
        exists R3, M3.
        split; [exact (mstepsF_trans s6a_segs RNG _ _ _ MS1 (mstepsF_trans s6a_segs RNG _ _ _ MS2 MS3))|].
        split; [exact (ib_mframe_trans v _ _ _ MF1 (ib_mframe_trans v _ _ _ MF2 MF3))|].
        split; [exact HM3|]. split; [exact HF3|]. split; [exact HL3|]. split; [exact Q400'|].
        split; [exact Q22' | exact Q19']. }
      rewrite (lsym_link (b_w b) h1 w1 h2 w2 E1 L E2).
      destruct L2 as (R2 & M2 & MS2 & MF2 & AO2 & HM2 & HF2 & HV2 & Q19' & Q24' & Q10' & Q12' & Q400 & Es2 & Ec2 & Ep2 & El2
                      & Hh2 & Hb2 & Eh2 & Hcb2 & Hin2).
      destruct (SUB (ir_hold (w_r w2)) ltac:(lia)) as (_ & NL2 & TM2). rewrite <- Eh2 in NL2, TM2.
      pose proof (code_bits_range h2) as Rb2. pose proof (code_val_range h2) as Rv2. pose proof (code_op_range h2) as Ro2.
      destruct (L2b (ir_hold (w_r w2)) ltac:(lia)) as (Ix2 & Bs2).
      pose proof HV2 as (V27'' & V18'' & V21''). pose proof HF2 as (F2'' & F8'' & F9'' & F23'' & F25'' & F3'' & F4'').
      cbn [b_w bset_w] in HM2.
      assert (Hh64'' : 0 <= ir_hold (w_r w2) < 2 ^ 64)
        by (assert (2 ^ ir_bits (w_r w2) <= 2 ^ 64) by (apply Z.pow_le_mono_r; lia); lia).
      pose proof (bm_sh _ _ _ _ HM2) as (_ & _ & ZS2 & _).
      assert (Hcofs2 : ib_cofs (is_lencode (w_s w2))) by (rewrite Es2; exact Hcofs).
      destruct (iba_tab_cells v C (w_s w2) M2 _ (bm_rod _ _ _ _ HM2) (bm_arrs _ _ _ _ HM2) Hcofs2) as (TAB2 & _ & _ & _).
      destruct (iba_tab_sh v C RNG M2 _ FP (bm_sh _ _ _ _ HM2) Hcofs2 ltac:(rewrite Es2; lia)) as (_ & ZA2 & _ & _).
      rewrite Es2 in TAB2, ZA2.
      assert (Cm2 : forall a n vv, cell s6a_segs M1 a n vv -> 0 <= a -> a + Z.of_nat n <= 2 ^ 64 ->
                    (a + Z.of_nat n <= NF + 32 \/ NF + 40 <= a) -> cell s6a_segs M2 a n vv).
      { intros a n vv Hc H1 H2 H3. eapply cell_agree_out; [exact AO2 | | lia | lia | exact Hc].
        intros y Hy Hin'. cbn [in_franges] in Hin'. lia. }
      destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA.IbA_LenSym2c.ls_end2 M2 R2 FA S (ib_codeptr v (is_lencode (w_s (b_w b)))) (cext (is_lencode (w_s (b_w b))))
                  (ls_idx2 h1 (ir_hold (w_r w2))) (code_bits h1) (ir_hold (w_r w2)) (ir_bits (w_r w2))
                  (ir_left (w_r w2)) (cat (is_codes (w_s (b_w b))) (is_lencode (w_s (b_w b)))) RNG
                  F9'' Q10' ltac:(rewrite <- Eh2; exact Q12') Q24' V27'' V18'' F25'' ltac:(lia) ltac:(lia) TA0 TAn
                  Ix2 Hh64'' ltac:(lia) ltac:(rewrite <- Eh2; lia) ltac:(rewrite El2, El; lia) DSF DAF AmF Am_S
                  AmA ZS2 ZA2 TAB2
                  ltac:(apply Cm2; [exact C240 | lia | cbn; lia | cbn; lia])
                  Q400 ltac:(fsl (bm_fr _ _ _ _ HM2))
                  ltac:(intros x Hx; apply (bm_map_S _ _ _ _ HM2); lia)
                  (fp_frame472 v RNG FP C) (fp_S v RNG FP) (fp_shS v RNG FP C) RA RAsh)
        as (R3 & MS3 & R3_27 & R3_18 & R3_26 & R3_10 & R3_19 & R3_20 & FR3).
      rewrite <- Eh2 in R3_27, R3_18, R3_26, R3_10.
      unfold lt_mem in MS3. rewrite <- Eh2 in MS3.
      set (M3 := wbytes M2 (zw (S + 108)) (Z_to_le_bytes 4 (code_val h2))) in *.
      set (w3 := lsym_len (code_val h2) (lsym_drop (code_bits h2) (lsym_drop (code_bits h1) w2))).
      assert (HM3 : IBMEM v (bset_w b w3) I0 M3).
      { apply (lt_ibmem (bset_w b w2) w3 I0 M2 (code_val h2) HM2); reflexivity. }
      assert (Cw3 : forall a n vv, cell s6a_segs M2 a n vv -> 0 <= a -> a + Z.of_nat n <= 2 ^ 64 ->
                    (a + Z.of_nat n <= S + 108 \/ S + 112 <= a) -> cell s6a_segs M3 a n vv).
      { intros a n vv Hc H1 H2 H4. subst M3.
        apply cell_write_other; [exact Hc | ..]; rewrite ?length_Z_to_le_bytes; lia. }
      exists R3, M3.
      split; [exact (mstepsF_trans s6a_segs RNG _ _ _ MS1 (mstepsF_trans s6a_segs RNG _ _ _ MS2 MS3))|].
      unfold lsE_post.
      split.
      { eapply ib_mframe_trans; [exact MF1|]. eapply ib_mframe_trans; [exact MF2|]. subst M3.
        apply ib_mframe_w; rewrite ?length_Z_to_le_bytes; [lia | lia | intros ? ?; do 3 right; left; lia]. }
      split; [exact HM3|].
      split; [unfold IBFIXL; rewrite !FR3 by reflexivity;
              split; [exact F2''|]; split; [exact F8''|]; split; [exact F9''|]; split; [exact F23''|];
              split; [exact F25''|]; split; [exact F3'' | exact F4'']|].
      split.
      { unfold IBVARS3S, w3, lsym_len, lsym_drop. cbn [w_r wset_r wset_s irset_bits irset_hold ir_hold ir_bits ir_have].
        rewrite !Z.shiftr_div_pow2 by lia.
        rewrite (wrap32_id (ir_bits (w_r w2) - code_bits h1)) by lia.
        rewrite (wrap32_id (ir_bits (w_r w2) - code_bits h1 - code_bits h2)) by lia.
        split; [exact R3_27|]. split; [exact R3_18|]. rewrite FR3 by reflexivity. exact V21''. }
      split; [exact R3_26|]. split; [exact R3_10|].
      split; [unfold w3, lsym_len, lsym_drop; cbn [w_r wset_r wset_s irset_bits irset_hold ir_left]; exact R3_19|].
      split; [exact R3_20|].
      split; [subst M3; apply cell_write_same; lia|].
      split; [apply Cw3; [exact Q400 | lia | cbn; lia | cbn; lia]|].
      split; [apply Cw3; [apply Cm2; [exact C240 | lia | cbn; lia | cbn; lia] | lia | cbn; lia | cbn; lia]|].
      split; [unfold w3, lsym_len, lsym_drop; cbn [w_r wset_r wset_s irset_bits irset_hold ir_put]; rewrite Ep2;
              apply Cw3; [apply Cm2; [exact C296 | lia | cbn; lia | cbn; lia] | lia | cbn; lia | cbn; lia]|].
      split; [unfold w3, lsym_len, lsym_drop; cbn [w_s wset_r wset_s]; rewrite Es2; reflexivity|].
      split; [unfold w3, lsym_len, lsym_drop; cbn [w_c wset_r wset_s]; rewrite Ec2, Ec; reflexivity|].
      split; [unfold w3, lsym_len, lsym_drop; cbn [w_r wset_r wset_s irset_bits irset_hold ir_put]; rewrite Ep2, Ep; reflexivity|].
      split; [unfold w3, lsym_len, lsym_drop; cbn [w_r wset_r wset_s irset_bits irset_hold ir_left]; rewrite El2, El; reflexivity|].
      split.
      { unfold w3, lsym_len, lsym_drop. cbn [w_r wset_r wset_s irset_bits irset_hold ir_hold ir_bits].
        rewrite !Z.shiftr_div_pow2 by lia.
        rewrite (wrap32_id (ir_bits (w_r w2) - code_bits h1)) by lia.
        rewrite (wrap32_id (ir_bits (w_r w2) - code_bits h1 - code_bits h2)) by lia.
        rewrite Z.div_div by (first [lia | apply Z.pow_pos_nonneg; lia]). rewrite <- Z.pow_add_r by lia.
        replace (ir_bits (w_r w2) - code_bits h1 - code_bits h2) with (ir_bits (w_r w2) - (code_bits h1 + code_bits h2))
          by lia.
        apply (IbA_LenSym5p.drop_lt _ _ _ Hh2). lia. }
      split.
      { unfold w3, lsym_len, lsym_drop. cbn [w_r wset_r wset_s irset_bits irset_hold ir_bits].
        rewrite (wrap32_id (ir_bits (w_r w2) - code_bits h1)) by lia.
        rewrite (wrap32_id (ir_bits (w_r w2) - code_bits h1 - code_bits h2)) by lia. lia. }
      split; [unfold w3, lsym_len, lsym_drop; cbn [w_r w_c wset_r wset_s irset_bits irset_hold ir_have ir_next]; exact Hin2|].
      split; [exact NL2 | apply (IbA_LenSym5p.term_ok_mono _ (15 - is_lenbits (w_s (b_w b)))); [lia | exact TM2]].
    - (* ===== not a link ===== *)
      assert (Lop : code_op h1 = 0 \/ 16 <= code_op h1).
      { destruct (Z_le_gt_dec 1 (code_op h1)); [|lia].
        destruct (Z_le_gt_dec (code_op h1) 15); [|lia]. exfalso.
        assert (X : lsym_islink h1 = true) by (apply IbA_LenSym5p.lsym_islink_iff; lia). congruence. }
      destruct Cases as [(Cop & TM1) | (Op1 & _)]; [|exfalso; lia].
      rewrite (lsym_term (b_w b) h1 w1 E1 L).
      destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA.IbA_LenSym2a.ls_term M1 R1 FA S (ib_codeptr v (is_lencode (w_s (b_w b)))) (cext (is_lencode (w_s (b_w b))))
                  (BITSv (ir_hold (w_r w1)) (is_lenbits (w_s (b_w b)))) (ir_hold (w_r w1)) (ir_bits (w_r w1))
                  (ir_left (w_r w1)) (cat (is_codes (w_s (b_w b))) (is_lencode (w_s (b_w b)))) RNG
                  F9' Q10 ltac:(rewrite <- Eh1; exact Q24) V27' V18' F25' ltac:(lia) ltac:(lia) TA0 TAn ltac:(lia) Hh64'
                  ltac:(rewrite <- Eh1; lia) ltac:(rewrite El; lia) DSF DAF AmF Am_S AmA ZS1 ZA TAB1 C240 C400a
                  ltac:(fsl Hfr1) W92
                  (fp_frame472 v RNG FP C) (fp_S v RNG FP) (fp_shS v RNG FP C) RA RAsh ltac:(rewrite <- Eh1; exact Lop))
        as (R3 & MS3 & R3_27 & R3_18 & R3_26 & R3_10 & R3_19 & R3_20 & FR3).
      rewrite <- Eh1 in R3_27, R3_18, R3_26, R3_10.
      unfold lt_mem in MS3. rewrite <- Eh1 in MS3.
      set (M3 := wbytes M1 (zw (S + 108)) (Z_to_le_bytes 4 (code_val h1))) in *.
      set (w3 := lsym_len (code_val h1) (lsym_drop (code_bits h1) w1)).
      assert (HM3 : IBMEM v (bset_w b w3) I0 M3).
      { apply (lt_ibmem (bset_w b w1) w3 I0 M1 (code_val h1) HM1); reflexivity. }
      assert (Cw3 : forall a n vv, cell s6a_segs M1 a n vv -> 0 <= a -> a + Z.of_nat n <= 2 ^ 64 ->
                    (a + Z.of_nat n <= S + 108 \/ S + 112 <= a) -> cell s6a_segs M3 a n vv).
      { intros a n vv Hc H1 H2 H4. subst M3.
        apply cell_write_other; [exact Hc | ..]; rewrite ?length_Z_to_le_bytes; lia. }
      exists R3, M3. split; [exact (mstepsF_trans s6a_segs RNG _ _ _ MS1 MS3)|].
      unfold lsE_post.
      split.
      { eapply ib_mframe_trans; [exact MF1|]. subst M3.
        apply ib_mframe_w; rewrite ?length_Z_to_le_bytes; [lia | lia | intros ? ?; do 3 right; left; lia]. }
      split; [exact HM3|].
      split; [unfold IBFIXL; rewrite !FR3 by reflexivity;
              split; [exact F2'|]; split; [exact F8'|]; split; [exact F9'|]; split; [exact F23'|];
              split; [exact F25'|]; split; [exact F3' | exact F4']|].
      split.
      { unfold IBVARS3S, w3, lsym_len, lsym_drop. cbn [w_r wset_r wset_s irset_bits irset_hold ir_hold ir_bits ir_have].
        rewrite Z.shiftr_div_pow2 by lia. rewrite (wrap32_id (ir_bits (w_r w1) - code_bits h1)) by lia.
        split; [exact R3_27|]. split; [exact R3_18|]. rewrite FR3 by reflexivity. exact V21'. }
      split; [exact R3_26|]. split; [exact R3_10|].
      split; [unfold w3, lsym_len, lsym_drop; cbn [w_r wset_r wset_s irset_bits irset_hold ir_left]; exact R3_19|].
      split; [exact R3_20|].
      split; [subst M3; apply cell_write_same; lia|].
      split; [apply Cw3; [exact C400a | lia | cbn; lia | cbn; lia]|].
      split; [apply Cw3; [exact C240 | lia | cbn; lia | cbn; lia]|].
      split; [unfold w3, lsym_len, lsym_drop; cbn [w_r wset_r wset_s irset_bits irset_hold ir_put];
              apply Cw3; [exact C296 | lia | cbn; lia | cbn; lia]|].
      split; [unfold w3, lsym_len, lsym_drop; cbn [w_s wset_r wset_s]; rewrite Es; reflexivity|].
      split; [unfold w3, lsym_len, lsym_drop; cbn [w_c wset_r wset_s]; exact Ec|].
      split; [unfold w3, lsym_len, lsym_drop; cbn [w_r wset_r wset_s irset_bits irset_hold ir_put]; exact Ep|].
      split; [unfold w3, lsym_len, lsym_drop; cbn [w_r wset_r wset_s irset_bits irset_hold ir_left]; exact El|].
      split.
      { unfold w3, lsym_len, lsym_drop. cbn [w_r wset_r wset_s irset_bits irset_hold ir_hold ir_bits].
        rewrite Z.shiftr_div_pow2 by lia. rewrite (wrap32_id (ir_bits (w_r w1) - code_bits h1)) by lia.
        apply (IbA_LenSym5p.drop_lt _ _ _ Hh1). lia. }
      split.
      { unfold w3, lsym_len, lsym_drop. cbn [w_r wset_r wset_s irset_bits irset_hold ir_bits].
        rewrite (wrap32_id (ir_bits (w_r w1) - code_bits h1)) by lia. lia. }
      split; [unfold w3, lsym_len, lsym_drop; cbn [w_r w_c wset_r wset_s irset_bits irset_hold ir_have ir_next]; exact Hin1|].
      split; [apply is_linkop_false; lia
             | apply (IbA_LenSym5p.term_ok_mono _ (is_lenbits (w_s (b_w b)))); [lia | exact TM1]].
  Qed.
End Sym.
End FXG.
