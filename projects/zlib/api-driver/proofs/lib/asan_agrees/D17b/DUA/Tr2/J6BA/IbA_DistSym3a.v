(* ZIB_A, arm group LEN (g-residue,           ): the distance code's first-level decode loop over the walk's relation on
   the dsl ASan image (the twin of                ), derived by                   from IbA_LenSym3a.ds_loop1 on the
   IbA_DistSym1a/1b/1c walks. The loop is cut at its have test dist_H, entered after a miss, so the statement is
   DECODE_k (S k) at a state that misses: a pull (IbA_DistSym1b.ds_pull, the input byte's shadow checked in its buffer,
   IbA_DistPre.ib_inbuf), then a hit at here (dist_B) or the have test again; no input at in()'s entry (ra = ds_R).
   zlib 1.4 (G, subagent of           ,           ; as unit-d's IbA_LenSym3a): a2 is a temporary in the slow decode
   (put is in frame 296), so the registers are IbA_Sto6a.IBVARS3S (hold, bits, have); s3 / s10 hold the shadow
   addresses of &distcode / &distbits, s6 the bit count (on a hit too: no S + 144 reload), s8 here.bits; left stays in
   frame 392. Edition b: the hit post also keeps s4 (x20, the shadow address of state->mode through the distance half). *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require ShadowSym.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.J6S Require Import InflMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require ZArmsGen.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.J6BP Require Import IbA_LenSp. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6BP Require Import IbA_LenSym0p. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6BP Require Import IbA_LenTabp.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbCtx6a IbLib6a IbMem6a IbIn6a IbFp6a IbA_Sto6a IbA_LenTaba IbA_LenFast2a IbA_DistPre IbA_DistSym1a IbA_DistSym1b IbA_DistSym1c.
Import ListNotations.
Local Open Scope Z_scope.
#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Local Ltac fsl Hfr :=
  apply (ib_fslot _ _); [exact Hfr | unfold ib_fslots; cbn [In]; repeat (first [left; reflexivity | right])].

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

Section Loop1.
  Variable v : ibcv.
  Hypothesis C : ibctx v.
  Variable RNG : footprint.
  Hypothesis FP : IBFP v RNG.
  Local Abbreviation S := (bc_S v). Local Abbreviation FA := (fa_of (bc_sp v)).
  Local Abbreviation NF := (bc_NF v). Local Abbreviation CP := (bc_CP v).

  Lemma ds_loop1 : forall (k : nat) (b : ibst) (I0 : Z) (R : bvmap 5 word) (M : word -> option byte) (ext : Z),
    IBMEM v b I0 M -> IBFIXL v R -> IBVARS3S (b_w b) R ->
    getr R 19 = zw ((S + 128) / 2 ^ 3 + 2147450880) -> getr R 26 = zw ((S + 140) / 2 ^ 3 + 2147450880) ->
    getr R 22 = zw (ir_bits (w_r (b_w b))) -> cell s6a_segs M (FA + 392) 8 (ir_left (w_r (b_w b))) ->
    is_mode (w_s (b_w b)) = LEN ->
    tab_ok DISTS (cat (is_codes (w_s (b_w b))) (is_distcode (w_s (b_w b)))) (is_distbits (w_s (b_w b))) ext = true ->
    ext <= cext (is_distcode (w_s (b_w b))) -> ib_cofs (is_distcode (w_s (b_w b))) ->
    0 <= ir_hold (w_r (b_w b)) < 2 ^ ir_bits (w_r (b_w b)) -> 0 <= ir_bits (w_r (b_w b)) < 64 ->
    (forall j, 0 <= j < ir_have (w_r (b_w b)) ->
               0 <= arr_get (ic_input (w_c (b_w b))) (ir_next (w_r (b_w b)) + j) < 256) ->
    15 < ir_bits (w_r (b_w b)) + 8 * Z.of_nat (Datatypes.S k) ->
    ir_bits (w_r (b_w b)) < code_bits (cat (is_codes (w_s (b_w b))) (is_distcode (w_s (b_w b)))
                                          (BITSv (ir_hold (w_r (b_w b))) (is_distbits (w_s (b_w b))))) ->
    match DECODE_k (Datatypes.S k) (is_distcode (w_s (b_w b))) (fun h => BITSv h (is_distbits (w_s (b_w b)))) code_bits
            (b_w b) with
    | ARun h1 w1 => exists R1 M1,
        mstepsF s6a_segs RNG (mkst R (zw dist_H) M s6a_rom) (mkst R1 (zw dist_B) M1 s6a_rom)
        /\ ib_mframe v M M1 /\ agree_out [(NF + 32, 8)] M M1 /\ IBMEM v (bset_w b w1) I0 M1 /\ IBFIXL v R1
        /\ IBVARS3S w1 R1
        /\ getr R1 19 = zw ((S + 128) / 2 ^ 3 + 2147450880) /\ getr R1 26 = zw ((S + 140) / 2 ^ 3 + 2147450880)
        /\ getr R1 10 = zw (ib_codeptr v (is_distcode (w_s (b_w b)))
                            + 4 * BITSv (ir_hold (w_r w1)) (is_distbits (w_s (b_w b))))
        /\ getr R1 24 = zw (code_bits h1) /\ getr R1 22 = zw (ir_bits (w_r w1))
        /\ getr R1 20 = getr R 20
        /\ cell s6a_segs M1 (FA + 392) 8 (ir_left (w_r w1))
        /\ w_s w1 = w_s (b_w b) /\ w_c w1 = w_c (b_w b)
        /\ ir_put (w_r w1) = ir_put (w_r (b_w b)) /\ ir_left (w_r w1) = ir_left (w_r (b_w b))
        /\ 0 <= ir_hold (w_r w1) < 2 ^ ir_bits (w_r w1) /\ 0 <= ir_bits (w_r w1) < 64
        /\ h1 = cat (is_codes (w_s (b_w b))) (is_distcode (w_s (b_w b)))
                    (BITSv (ir_hold (w_r w1)) (is_distbits (w_s (b_w b))))
        /\ code_bits h1 <= ir_bits (w_r w1)
        /\ (forall j, 0 <= j < ir_have (w_r w1) -> 0 <= arr_get (ic_input (w_c w1)) (ir_next (w_r w1) + j) < 256)
    | ALeave w1 => exists R1 M1,
        mstepsF s6a_segs RNG (mkst R (zw dist_H) M s6a_rom) (mkst R1 (zw AddrA.f_ib_in) M1 s6a_rom)
        /\ ib_mframe v M M1 /\ agree_out [(NF + 32, 8)] M M1 /\ IBMEM v (bset_w b w1) I0 M1 /\ IBFIXL v R1
        /\ ir_have (w_r w1) = 0 /\ cell s6a_segs M1 (FA + 392) 8 (ir_left (w_r w1))
        /\ getr R1 10 = zw CP /\ getr R1 11 = zw (NF + 32) /\ getr R1 1 = zw ds_R
    | ARet _ _ => False
    end.
  Proof using C FP.
    induction k as [|k IH]; intros b I0 R M ext HM HF HV G19 G25 G20 C400 Hm T Hext Hcofs Hh Hb Hin Hk Miss.
    all: pose proof (bx_sp v C) as (Csp1 & Csp2 & Csp3 & Csp4).
    all: pose proof (bx_S v C) as (CS1 & CS2 & CS3).
    all: pose proof (bx_NF v C) as (CNF1 & CNF2 & CNF3).
    all: pose proof (bx_CP v C) as (CC1 & CC2 & CC3).
    all: pose proof (bx_am v C) as (Am_C & Am_F & Am_N & Am_Z & Am_S & _).
    all: pose proof (fa_of_bounds (bc_sp v)) as (Fa1 & Fa2).
    all: pose proof (bx_d_fN v C) as DfN.
    all: unfold IB_SAVE, IB_NFR in *.
    all: assert (S47 : S + 7176 <= 2 ^ 47) by (clear - Am_S; unfold amem_rng, SHB, HIGHMEM_LO in Am_S; lia).
    all: assert (AmF : amem_rng FA 472) by (clear - Am_F Fa1 Fa2; unfold amem_rng in *; lia).
    all: assert (DSF : S + 7176 <= FA \/ FA + 472 <= S)
           by (assert (P : forall x, S <= x < S + 7176 -> ~ (FA <= x < FA + (bc_sp v - FA)))
                 by (intros x Hx; pose proof (proj1 (proj2 (bx_d_sS v C x Hx))) as H; lia);
               pose proof (ptw_iv S 7176 FA (bc_sp v - FA) ltac:(lia) ltac:(lia) P); lia).
    all: assert (DNS : NF + 40 <= S \/ S + 7176 <= NF + 32)
           by (assert (P : forall x, S <= x < S + 7176 -> ~ (NF <= x < NF + 64))
                 by (intros x Hx; exact (proj2 (proj2 (bx_d_sS v C x Hx))));
               pose proof (ptw_iv S 7176 NF 64 ltac:(lia) ltac:(lia) P); lia).
    all: assert (DNF : NF + 40 <= FA \/ FA + 472 <= NF + 32) by lia.
    all: pose proof HF as (F2 & F8 & F9 & F23 & F24 & F3 & F4).
    all: pose proof HV as (V26 & V18 & V21).
    all: pose proof (bm_fr _ _ _ _ HM) as Hfr.
    all: pose proof (bm_sh _ _ _ _ HM) as (_ & _ & ZS & _).
    all: destruct (bm_tabs _ _ _ _ HM Hm) as (_ & C104 & _ & C120 & _).
    all: destruct (iba_tab_cells v C _ M _ (bm_rod _ _ _ _ HM) (bm_arrs _ _ _ _ HM) Hcofs) as (TAB & TABr & TA0 & TAn).
    all: pose proof (tab1_facts DISTS _ _ ext (ir_hold (w_r (b_w b))) T ltac:(lia)) as (Ix & Rlb & Bcb & _).
    all: cbv zeta in Ix, Bcb.
    all: destruct (iba_tab_sh v C RNG M _ FP (bm_sh _ _ _ _ HM) Hcofs ltac:(lia)) as (AmA & ZA & RA & RAsh).
    all: assert (DNA : NF + 40 <= ib_codeptr v (is_distcode (w_s (b_w b)))
                       \/ ib_codeptr v (is_distcode (w_s (b_w b))) + 4 * cext (is_distcode (w_s (b_w b))) <= NF + 32)
           by (clear - DNS CNF1 Hcofs CS1; destruct (is_distcode (w_s (b_w b))) as [o| |];
               cbn [ib_codeptr cext ib_cofs] in *; unfold IB_LENFIX, IB_DISTFIX in *; lia).
    all: destruct (Z.eq_dec (ir_have (w_r (b_w b))) 0) as [H0|H1].
    (* no input: up to in() *)
    1, 3: rewrite decode_k_leave by (first [rewrite code_at_cat; exact Miss | exact H0]);
          rewrite H0 in V21;
          destruct (ds_call RNG M R FA NF CP F9 V21 F23 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(fsl Hfr) ltac:(fsl Hfr)
                      (fp_frame472 v RNG FP C))
            as (R1 & MS & R1_10 & R1_11 & R1_1 & FR1);
          exists R1, M; split; [exact MS|]; split; [apply ib_mframe_refl|]; split; [apply agree_out_refl|];
          split; [destruct b; exact HM|]; split; [unfold IBFIXL; rewrite !FR1 by reflexivity; exact HF|];
          split; [exact H0|]; split; [exact C400|];
          split; [exact R1_10|]; split; [exact R1_11 | exact R1_1].
    all: rewrite decode_k_pull by (first [rewrite code_at_cat; exact Miss | exact H1]).
    all: change (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6BP.IbLib6p.pull1 (b_w b)) with (pull1 (b_w b)).
    all: assert (Hb40 : 0 <= ir_bits (w_r (b_w b)) <= 40) by (rewrite ?Nat2Z.inj_succ in Hk; cbn [Z.of_nat] in Hk; lia).
    all: assert (Hhv : 0 < ir_have (w_r (b_w b)) < 2 ^ 31)
           by (pose proof (bm_inrng _ _ _ _ HM) as (Hv0 & Hv1); pose proof (bx_INP v C) as (CI1 & CI2 & CI3);
               pose proof (bx_NIN v C) as (CN1 & CN2 & CN3 & CN4); lia).
    all: destruct (ib_inbuf v C RNG FP b I0 M HM ltac:(lia)) as (P & L & HP & HL & HPL & HPx & HPx2 & DPN & AmP & Zp & Rp & Rpsh).
    all: destruct (ds_have RNG M R (ir_have (w_r (b_w b))) V21 Hhv) as (R0 & MS0 & FR0).
    all: assert (HF0 : IBFIXL v R0) by (unfold IBFIXL; rewrite !FR0; exact HF).
    all: assert (G19' : getr R0 19 = zw ((S + 128) / 2 ^ 3 + 2147450880)) by (rewrite FR0; exact G19).
    all: assert (G25' : getr R0 26 = zw ((S + 140) / 2 ^ 3 + 2147450880)) by (rewrite FR0; exact G25).
    all: assert (G20' : getr R0 22 = zw (ir_bits (w_r (b_w b)))) by (rewrite FR0; exact G20).
    all: assert (F9' : getr R0 9 = zw FA) by (rewrite FR0; exact F9).
    all: assert (F23' : getr R0 23 = zw (NF + 32)) by (rewrite FR0; exact F23).
    all: assert (F24' : getr R0 25 = zw SHB) by (rewrite FR0; exact F24).
    all: assert (V26' : getr R0 27 = zw (ir_hold (w_r (b_w b)))) by (rewrite FR0; exact V26).
    all: assert (V18' : getr R0 18 = zw (ir_bits (w_r (b_w b)))) by (rewrite FR0; exact V18).
    all: assert (V21' : getr R0 21 = zw (ir_have (w_r (b_w b)))) by (rewrite FR0; exact V21).
    all: pose proof (bm_in _ _ _ _ HM 0 ltac:(lia)) as Cby; cbv beta in Cby; rewrite Z.mul_0_r, !Z.add_0_r in Cby.
    all: pose proof (Hin 0 ltac:(lia)) as Hby; rewrite Z.add_0_r in Hby.
    all: pose proof (ibmem_pull1 v C b I0 M HM ltac:(lia)) as HM1.
    all: assert (Ph : ir_hold (w_r (pull1 (b_w b)))
                      = ir_hold (w_r (b_w b)) + arr_get (ic_input (w_c (b_w b))) (ir_next (w_r (b_w b)))
                                                * 2 ^ ir_bits (w_r (b_w b))) by (apply pull1a_hold40; lia).
    all: assert (Pb : ir_bits (w_r (pull1 (b_w b))) = ir_bits (w_r (b_w b)) + 8)
           by (unfold pull1; cbn [w_r wset_r ir_bits]; apply wrap32_id; lia).
    all: assert (Pv : ir_have (w_r (pull1 (b_w b))) = ir_have (w_r (b_w b)) - 1)
           by (unfold pull1; cbn [w_r wset_r ir_have]; apply wrap32_id; lia).
    all: assert (Pin : forall j, 0 <= j < ir_have (w_r (pull1 (b_w b))) ->
                       0 <= arr_get (ic_input (w_c (pull1 (b_w b)))) (ir_next (w_r (pull1 (b_w b))) + j) < 256)
           by (intros j Hj; rewrite Pv in Hj; unfold pull1; cbn [w_c w_r wset_r ir_next];
               replace (ir_next (w_r (b_w b)) + 1 + j) with (ir_next (w_r (b_w b)) + (1 + j)) by lia; apply Hin; lia).
    all: assert (Ph2 : 0 <= ir_hold (w_r (pull1 (b_w b))) < 2 ^ ir_bits (w_r (pull1 (b_w b))))
           by (rewrite Ph, Pb; apply pull1a_lt40; lia).
    all: pose proof (tab1_facts DISTS _ _ ext (ir_hold (w_r (pull1 (b_w b)))) T ltac:(lia)) as (Ix' & _ & Bcb' & _).
    all: cbv zeta in Ix', Bcb'; rewrite Ph in Ix', Bcb'.
    all: assert (MFw : ib_mframe v M (wbytes M (zw (NF + 32)) (Z_to_le_bytes 8 (I0 + ir_next (w_r (b_w b)) + 1))))
           by (apply ib_mframe_w; rewrite ?length_Z_to_le_bytes; [lia | lia | intros ? ?; right; left; lia]).
    all: assert (C400' : cell s6a_segs (wbytes M (zw (NF + 32)) (Z_to_le_bytes 8 (I0 + ir_next (w_r (b_w b)) + 1)))
                           (FA + 392) 8 (ir_left (w_r (b_w b))))
           by (apply cell_write_other; [exact C400 | ..]; rewrite ?length_Z_to_le_bytes; lia).
    all: assert (AOw : agree_out [(NF + 32, 8)] M (wbytes M (zw (NF + 32)) (Z_to_le_bytes 8 (I0 + ir_next (w_r (b_w b)) + 1))))
           by (apply agree_out_wbytes; [apply agree_out_refl | lia | rewrite length_Z_to_le_bytes; lia |];
               intros ? ?; cbn [in_franges]; rewrite length_Z_to_le_bytes in *; cbn in *; lia).
    all: assert (HV1 : forall R1, getr R1 27 = zw (ir_hold (w_r (b_w b)) + arr_get (ic_input (w_c (b_w b)))
                                                   (ir_next (w_r (b_w b))) * 2 ^ ir_bits (w_r (b_w b))) ->
                       getr R1 18 = zw (ir_bits (w_r (b_w b)) + 8) -> getr R1 21 = zw (ir_have (w_r (b_w b)) - 1) ->
                       IBVARS3S (pull1 (b_w b)) R1)
           by (intros R1 Q26 Q18 Q21; unfold IBVARS3S; rewrite Ph, Pb, Pv;
               split; [exact Q26|]; split; [exact Q18 | exact Q21]).
    all: destruct (Z_le_gt_dec (code_bits (cat (is_codes (w_s (b_w b))) (is_distcode (w_s (b_w b)))
                                   (BITSv (ir_hold (w_r (b_w b)) + arr_get (ic_input (w_c (b_w b)))
                                           (ir_next (w_r (b_w b))) * 2 ^ ir_bits (w_r (b_w b)))
                                          (is_distbits (w_s (b_w b))))))
                               (ir_bits (w_r (b_w b)) + 8)) as [Hit|Miss'].
    (* a hit after the byte (one trip left, or more) *)
    1, 3: destruct (ds_pull M R0 FA NF S (ib_codeptr v (is_distcode (w_s (b_w b)))) (cext (is_distcode (w_s (b_w b))))
                      (ir_hold (w_r (b_w b))) (ir_bits (w_r (b_w b))) (ir_have (w_r (b_w b)))
                      (I0 + ir_next (w_r (b_w b))) (arr_get (ic_input (w_c (b_w b))) (ir_next (w_r (b_w b))))
                      (is_distbits (w_s (b_w b))) P L (cat (is_codes (w_s (b_w b))) (is_distcode (w_s (b_w b)))) RNG
                      F9' F23' F24' G19' G25' V26' V18' G20' V21' ltac:(lia) ltac:(lia) ltac:(lia) TA0 TAn Hh Hb40 ltac:(lia)
                      Hhv Hby ltac:(lia) HP HL HPL ltac:(lia) DPN DNS DNA DNF AmF Am_N Am_S AmA AmP ZS ZA Zp
                      (bm_next _ _ _ _ HM) Cby ltac:(fsl Hfr) ltac:(fsl Hfr) C104 C120 TAB
                      ltac:(intros x Hx; apply (bm_map_N _ _ _ _ HM); unfold IB_NFR; lia)
                      (fp_frame472 v RNG FP C) (fp_S v RNG FP) (fp_shS v RNG FP C) RA RAsh (fp_nfslot v RNG FP) Rp Rpsh
                      true Hit)
            as (R1 & MS1 & R1_26 & R1_18 & R1_21 & R1_10 & R1_24 & R1_22 & FR1);
          first [rewrite decode_k_zero
                | rewrite decode_k_hit by (rewrite code_at_cat; change (w_s (pull1 (b_w b))) with (w_s (b_w b));
                                           rewrite Ph, Pb; exact Hit)];
          rewrite code_at_cat; change (w_s (pull1 (b_w b))) with (w_s (b_w b));
          exists R1, (wbytes M (zw (NF + 32)) (Z_to_le_bytes 8 (I0 + ir_next (w_r (b_w b)) + 1)));
          split; [exact (mstepsF_trans s6a_segs RNG _ _ _ MS0 MS1)|]; split; [exact MFw|]; split; [exact AOw|]; split; [exact HM1|];
          split; [unfold IBFIXL; rewrite !FR1 by reflexivity; exact HF0|];
          split; [apply HV1; [exact R1_26 | exact R1_18 | exact R1_21]|];
          split; [rewrite FR1 by reflexivity; exact G19'|]; split; [rewrite FR1 by reflexivity; exact G25'|];
          split; [rewrite Ph; exact R1_10|]; split; [rewrite Ph; exact R1_24|]; split; [rewrite Pb; exact R1_22|];
          split; [rewrite FR1 by reflexivity; apply FR0|];
          split; [exact C400'|];
          split; [reflexivity|]; split; [reflexivity|]; split; [reflexivity|]; split; [reflexivity|];
          split; [exact Ph2|]; split; [rewrite Pb; lia|]; split; [reflexivity|];
          split; [rewrite Ph, Pb; exact Hit | exact Pin].
    (* one trip left and still a miss: impossible, here.bits <= lenbits <= 15 < bits + 8 *)
    - exfalso. rewrite ?Nat2Z.inj_succ in Hk. cbn [Z.of_nat] in Hk. lia.
    (* more trips and still a miss: the have test again, then the trips left *)
    - apply Z.gt_lt in Miss'.
      destruct (ds_pull M R0 FA NF S (ib_codeptr v (is_distcode (w_s (b_w b)))) (cext (is_distcode (w_s (b_w b))))
                  (ir_hold (w_r (b_w b))) (ir_bits (w_r (b_w b))) (ir_have (w_r (b_w b)))
                  (I0 + ir_next (w_r (b_w b))) (arr_get (ic_input (w_c (b_w b))) (ir_next (w_r (b_w b))))
                  (is_distbits (w_s (b_w b))) P L (cat (is_codes (w_s (b_w b))) (is_distcode (w_s (b_w b)))) RNG
                  F9' F23' F24' G19' G25' V26' V18' G20' V21' ltac:(lia) ltac:(lia) ltac:(lia) TA0 TAn Hh Hb40 ltac:(lia)
                  Hhv Hby ltac:(lia) HP HL HPL ltac:(lia) DPN DNS DNA DNF AmF Am_N Am_S AmA AmP ZS ZA Zp
                  (bm_next _ _ _ _ HM) Cby ltac:(fsl Hfr) ltac:(fsl Hfr) C104 C120 TAB
                  ltac:(intros x Hx; apply (bm_map_N _ _ _ _ HM); unfold IB_NFR; lia)
                  (fp_frame472 v RNG FP C) (fp_S v RNG FP) (fp_shS v RNG FP C) RA RAsh (fp_nfslot v RNG FP) Rp Rpsh
                  false Miss')
        as (R1 & MS1 & R1_26 & R1_18 & R1_21 & R1_10 & R1_24 & R1_22 & FR1).
      assert (HF1 : IBFIXL v R1) by (unfold IBFIXL; rewrite !FR1 by reflexivity; exact HF0).
      assert (HV1' : IBVARS3S (pull1 (b_w b)) R1) by (apply HV1; [exact R1_26 | exact R1_18 | exact R1_21]).
      specialize (IH (bset_w b (pull1 (b_w b))) I0 R1 _ ext HM1 HF1 HV1'
                    ltac:(rewrite FR1 by reflexivity; exact G19') ltac:(rewrite FR1 by reflexivity; exact G25')
                    ltac:(cbn [b_w bset_w]; rewrite Pb; exact R1_22) C400' Hm T Hext Hcofs Ph2
                    ltac:(cbn [b_w bset_w]; rewrite Pb; lia) Pin
                    ltac:(cbn [b_w bset_w]; rewrite Pb; rewrite !Nat2Z.inj_succ in Hk |- *; lia)
                    ltac:(cbn [b_w bset_w]; change (w_s (pull1 (b_w b))) with (w_s (b_w b)); rewrite Ph, Pb;
                          exact Miss')).
      change (b_w (bset_w b (pull1 (b_w b)))) with (pull1 (b_w b)) in IH.
      change (w_s (pull1 (b_w b))) with (w_s (b_w b)) in IH.
      change (w_c (pull1 (b_w b))) with (w_c (b_w b)) in IH.
      destruct (DECODE_k (Datatypes.S k) (is_distcode (w_s (b_w b))) (fun h => BITSv h (is_distbits (w_s (b_w b))))
                  code_bits (pull1 (b_w b))) as [h1 w2 | w2 | rc w2]; [| | exact IH].
      + destruct IH as (R2 & M2 & MS2 & MF2 & AO2 & HM2 & HF2 & HV2 & Q19 & Q25 & Q10 & Q22 & Q20 & QS & Q400 & Es & Ec & Ep & El
                        & Hh2 & Hb2 & Eh1 & Hcb2 & Hin2).
        exists R2, M2. split; [exact (mstepsF_trans s6a_segs RNG _ _ _ MS0 (mstepsF_trans s6a_segs RNG _ _ _ MS1 MS2))|].
        split; [eapply ib_mframe_trans; [exact MFw | exact MF2]|].
        split; [exact (agree_out_trans _ _ _ _ AOw AO2)|].
        split; [exact HM2|]. split; [exact HF2|]. split; [exact HV2|]. split; [exact Q19|]. split; [exact Q25|].
        split; [exact Q10|]. split; [exact Q22|]. split; [exact Q20|].
        split; [rewrite QS, FR1 by reflexivity; apply FR0|]. split; [exact Q400|].
        split; [exact Es|]. split; [exact Ec|]. split; [exact Ep|]. split; [exact El|]. split; [exact Hh2|].
        split; [exact Hb2|]. split; [exact Eh1|]. split; [exact Hcb2 | exact Hin2].
      + destruct IH as (R2 & M2 & MS2 & MF2 & AO2 & HM2 & HF2 & Hz2 & Q400 & Q10 & Q11 & Q1).
        exists R2, M2. split; [exact (mstepsF_trans s6a_segs RNG _ _ _ MS0 (mstepsF_trans s6a_segs RNG _ _ _ MS1 MS2))|].
        split; [eapply ib_mframe_trans; [exact MFw | exact MF2]|].
        split; [exact (agree_out_trans _ _ _ _ AOw AO2)|].
        split; [exact HM2|]. split; [exact HF2|]. split; [exact Hz2|]. split; [exact Q400|].
        split; [exact Q10|]. split; [exact Q11 | exact Q1].
  Qed.
End Loop1.
End FXG.
