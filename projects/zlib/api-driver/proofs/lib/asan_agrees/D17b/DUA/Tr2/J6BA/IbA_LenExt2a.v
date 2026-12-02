(* ZIB_A, arm group LEN (g-residue,           ): the length's NEEDBITS(extra) loop over the walk's relation on the dsl
   ASan image (the twin of                's dx_loop). The loop is cut at its have test lx_H (IbA_LenExt1b), entered
   with too few bits: a pull (IbA_LenExt1b.lx_pull, the input byte's shadow checked in its buffer, ib_inbuf), then the
   add lx_D (a0 = extra, reloaded from state + 100) or the have test again; no input at in()'s entry (ra = lx_R). s3 /
   s6 hold &extra and its shadow address, s9 = in_desc; left stays in frame 400.
   zlib 1.4 (unit-d           ): s3 = &extra (S + 116), a3 = its shadow address (also in frame 344, which in()'s
   return reloads), s10 = in() (the call is `jalr s10`, in_desc from frame 432), hold / bits / have in s11 / s2 / s5
   (IbA_Sto6a.IBVARS3S). The post states the registers the walk keeps as a frame clause. ib_inbuf, pull1a_hold40 and
   pull1a_lt40 come from IbA_DistPre. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState InflateArms InfBack.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Segs6a ShadowE1.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.J6S Require Import InflMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require ZArmsGen.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbCtx6a IbLib6a IbMem6a IbIn6a IbPull6a IbFp6a IbA_Sto6a IbA_DistPre IbA_LenExt1a IbA_LenExt1b.
Import ListNotations.
Local Open Scope Z_scope.
#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Local Ltac fsl Hfr :=
  apply (ib_fslot _ _); [exact Hfr | unfold ib_fslots; cbn [In]; repeat (first [left; reflexivity | right])].
(* a frame clause through two walks *)
Local Ltac fr2 FB FA :=
  intros q Hq; rewrite FB by (eapply reg_in_sub; [| exact Hq]; reflexivity);
  first [exact (FA q Hq) | apply FA; eapply reg_in_sub; [| exact Hq]; reflexivity].

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.
Section Loop.
  Variable v : ibcv.
  Hypothesis C : ibctx v.
  Variable RNG : footprint.
  Hypothesis FP : IBFP v RNG.
  Local Abbreviation S := (bc_S v). Local Abbreviation FA := (fa_of (bc_sp v)).
  Local Abbreviation NF := (bc_NF v). Local Abbreviation CP := (bc_CP v).

  Lemma lx_loop : forall (k : nat) (b : ibst) (I0 : Z) (R : bvmap 5 word) (M : word -> option byte) (e : Z),
    IBMEM v b I0 M -> IBFIXL v R -> IBVARS3S (b_w b) R ->
    getr R 26 = zw AddrA.f_ib_in -> getr R 19 = zw (S + 116) -> getr R 13 = zw ((S + 116) / 2 ^ 3 + 2147450880) ->
    cell s6a_segs M (S + 116) 4 e -> 1 <= e <= 15 ->
    0 <= ir_bits (w_r (b_w b)) < e -> 0 <= ir_hold (w_r (b_w b)) < 2 ^ ir_bits (w_r (b_w b)) ->
    (forall j, 0 <= j < ir_have (w_r (b_w b)) ->
               0 <= arr_get (ic_input (w_c (b_w b))) (ir_next (w_r (b_w b)) + j) < 256) ->
    e <= ir_bits (w_r (b_w b)) + 8 * Z.of_nat k ->
    match NEEDBITS_k k e (b_w b) with
    | ARun _ w1 => exists R1 M1,
        mstepsF s6a_segs RNG (mkst R (zw lx_H) M s6a_rom) (mkst R1 (zw lx_D) M1 s6a_rom)
        /\ ib_mframe v M M1 /\ agree_out [(NF + 32, 8)] M M1 /\ IBMEM v (bset_w b w1) I0 M1
        /\ IBVARS3S w1 R1 /\ getr R1 10 = zw e
        /\ (forall q, reg_in q [10; 11; 12; 18; 21; 27]%bv = false -> getr R1 q = getr R q)
        /\ w_s w1 = w_s (b_w b) /\ w_c w1 = w_c (b_w b)
        /\ ir_put (w_r w1) = ir_put (w_r (b_w b)) /\ ir_left (w_r w1) = ir_left (w_r (b_w b))
        /\ 0 <= ir_hold (w_r w1) < 2 ^ ir_bits (w_r w1) /\ e <= ir_bits (w_r w1) < e + 8
        /\ (forall j, 0 <= j < ir_have (w_r w1) -> 0 <= arr_get (ic_input (w_c w1)) (ir_next (w_r w1) + j) < 256)
    | ALeave w1 => exists R1 M1,
        mstepsF s6a_segs RNG (mkst R (zw lx_H) M s6a_rom) (mkst R1 (zw AddrA.f_ib_in) M1 s6a_rom)
        /\ ib_mframe v M M1 /\ agree_out [(NF + 32, 8)] M M1 /\ IBMEM v (bset_w b w1) I0 M1
        /\ (forall q, reg_in q [1; 10; 11; 12; 18; 21; 27]%bv = false -> getr R1 q = getr R q)
        /\ ir_have (w_r w1) = 0 /\ ir_left (w_r w1) = ir_left (w_r (b_w b))
        /\ getr R1 10 = zw CP /\ getr R1 11 = zw (NF + 32) /\ getr R1 1 = zw lx_R
    | ARet _ _ => False
    end.
  Proof using C FP.
    induction k as [|k IH]; intros b I0 R M e HM HF HV G26 G19 G13 C100 He Hb Hh Hin Hk;
      [exfalso; cbn [Z.of_nat] in Hk; lia|].
    pose proof (bx_sp v C) as (Csp1 & Csp2 & Csp3 & Csp4).
    pose proof (bx_S v C) as (CS1 & CS2 & CS3).
    pose proof (bx_NF v C) as (CNF1 & CNF2 & CNF3).
    pose proof (bx_CP v C) as (CC1 & CC2 & CC3).
    pose proof (bx_am v C) as (Am_C & Am_F & Am_N & Am_Z & Am_S & _).
    pose proof (fa_of_bounds (bc_sp v)) as (Fa1 & Fa2).
    unfold IB_SAVE, IB_NFR in *.
    assert (S47 : S + 7176 <= 2 ^ 47) by (clear - Am_S; unfold amem_rng, SHB, HIGHMEM_LO in Am_S; lia).
    assert (DNS : NF + 40 <= S \/ S + 7176 <= NF + 32)
      by (assert (P : forall x, S <= x < S + 7176 -> ~ (NF <= x < NF + 64))
            by (intros x Hx; exact (proj2 (proj2 (bx_d_sS v C x Hx))));
          pose proof (ptw_iv S 7176 NF 64 ltac:(lia) ltac:(lia) P); lia).
    pose proof HF as (F2 & F8 & F9 & F23 & F25 & F3 & F4).
    pose proof HV as (V27 & V18 & V21).
    pose proof (bm_fr _ _ _ _ HM) as Hfr.
    pose proof (bm_sh _ _ _ _ HM) as (_ & _ & ZS & _).
    destruct (Z.eq_dec (ir_have (w_r (b_w b))) 0) as [H0|H1].
    - (* no input: up to in() *)
      rewrite (needbits_k_leave k e (b_w b) ltac:(lia) H0). rewrite H0 in V21.
      destruct (lx_call RNG M R FA NF CP F9 V21 F23 G26 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(fsl Hfr)
                  (fp_frame472 v RNG FP C))
        as (R1 & MS & R1_10 & R1_11 & R1_1 & FR1).
      exists R1, M. split; [exact MS|]. split; [apply ib_mframe_refl|]. split; [apply agree_out_refl|].
      split; [destruct b; exact HM|].
      split; [intros q Hq; apply FR1; eapply reg_in_sub; [| exact Hq]; reflexivity|].
      split; [exact H0|]. split; [reflexivity|]. split; [exact R1_10|]. split; [exact R1_11 | exact R1_1].
    - (* one byte off next *)
      rewrite (needbits_k_pull k e (b_w b) ltac:(lia) H1).
      assert (Hhv : 0 < ir_have (w_r (b_w b)) < 2 ^ 31)
        by (pose proof (bm_inrng _ _ _ _ HM) as (Hv0 & Hv1); pose proof (bx_INP v C) as (CI1 & CI2 & CI3);
            pose proof (bx_NIN v C) as (CN1 & CN2 & CN3 & CN4); lia).
      destruct (ib_inbuf v C RNG FP b I0 M HM ltac:(lia))
        as (P & L & HP & HL & HPL & HPx & HPx2 & DPN & AmP & Zp & Rp & Rpsh).
      destruct (lx_have RNG M R (ir_have (w_r (b_w b))) V21 Hhv) as (R0 & MS0 & FR0).
      pose proof (bm_in _ _ _ _ HM 0 ltac:(lia)) as Cby. cbv beta in Cby. rewrite Z.mul_0_r, !Z.add_0_r in Cby.
      pose proof (Hin 0 ltac:(lia)) as Hby. rewrite Z.add_0_r in Hby.
      pose proof (ibmem_pull1 v C b I0 M HM ltac:(lia)) as HM1.
      assert (Ph : ir_hold (w_r (pull1 (b_w b)))
                   = ir_hold (w_r (b_w b)) + arr_get (ic_input (w_c (b_w b))) (ir_next (w_r (b_w b)))
                                             * 2 ^ ir_bits (w_r (b_w b))) by (apply pull1a_hold40; lia).
      assert (Pb : ir_bits (w_r (pull1 (b_w b))) = ir_bits (w_r (b_w b)) + 8)
        by (unfold pull1; cbn [w_r wset_r ir_bits]; apply wrap32_id; lia).
      assert (Pv : ir_have (w_r (pull1 (b_w b))) = ir_have (w_r (b_w b)) - 1)
        by (unfold pull1; cbn [w_r wset_r ir_have]; apply wrap32_id; lia).
      assert (Pin : forall j, 0 <= j < ir_have (w_r (pull1 (b_w b))) ->
                    0 <= arr_get (ic_input (w_c (pull1 (b_w b)))) (ir_next (w_r (pull1 (b_w b))) + j) < 256)
        by (intros j Hj; rewrite Pv in Hj; unfold pull1; cbn [w_c w_r wset_r ir_next];
            replace (ir_next (w_r (b_w b)) + 1 + j) with (ir_next (w_r (b_w b)) + (1 + j)) by lia; apply Hin; lia).
      assert (Ph2 : 0 <= ir_hold (w_r (pull1 (b_w b))) < 2 ^ ir_bits (w_r (pull1 (b_w b))))
        by (rewrite Ph, Pb; apply pull1a_lt40; lia).
      assert (MFw : ib_mframe v M (wbytes M (zw (NF + 32)) (Z_to_le_bytes 8 (I0 + ir_next (w_r (b_w b)) + 1))))
        by (apply ib_mframe_w; rewrite ?length_Z_to_le_bytes; [lia | lia | intros ? ?; right; left; lia]).
      assert (AOw : agree_out [(NF + 32, 8)] M (wbytes M (zw (NF + 32)) (Z_to_le_bytes 8 (I0 + ir_next (w_r (b_w b)) + 1))))
        by (apply agree_out_wbytes; [apply agree_out_refl | lia | rewrite length_Z_to_le_bytes; lia |];
            intros ? ?; cbn [in_franges]; rewrite length_Z_to_le_bytes in *; cbn in *; lia).
      assert (C100' : cell s6a_segs (wbytes M (zw (NF + 32)) (Z_to_le_bytes 8 (I0 + ir_next (w_r (b_w b)) + 1)))
                        (S + 116) 4 e)
        by (apply cell_write_other; [exact C100 | ..]; rewrite ?length_Z_to_le_bytes; lia).
      destruct (lx_pull M R0 NF S e (ir_hold (w_r (b_w b))) (ir_bits (w_r (b_w b))) (ir_have (w_r (b_w b)))
                  (I0 + ir_next (w_r (b_w b))) (arr_get (ic_input (w_c (b_w b))) (ir_next (w_r (b_w b)))) P L RNG
                  ltac:(rewrite FR0; exact F23) ltac:(rewrite FR0; exact F25) ltac:(rewrite FR0; exact G19)
                  ltac:(rewrite FR0; exact G13) ltac:(rewrite FR0; exact V27) ltac:(rewrite FR0; exact V18)
                  ltac:(rewrite FR0; exact V21) ltac:(lia) ltac:(lia) He Hh Hb Hhv Hby HP HL HPL ltac:(lia) DPN DNS
                  Am_N Am_S AmP ZS Zp (bm_next _ _ _ _ HM) Cby C100
                  ltac:(intros x Hx; apply (bm_map_N _ _ _ _ HM); unfold IB_NFR; lia)
                  (fp_S v RNG FP) (fp_shS v RNG FP C) (fp_nfslot v RNG FP) Rp Rpsh)
        as (R1 & MS1 & R1_27 & R1_18 & R1_21 & R1_10 & FR1).
      unfold lxp_mem in MS1.
      assert (FR10 : forall q, reg_in q [10; 11; 12; 18; 21; 27]%bv = false -> getr R1 q = getr R q)
        by (intros q Hq; rewrite (FR1 q Hq); apply FR0).
      assert (HF1 : IBFIXL v R1) by (unfold IBFIXL; rewrite !FR10 by reflexivity; exact HF).
      assert (HV1' : IBVARS3S (pull1 (b_w b)) R1)
        by (unfold IBVARS3S; rewrite Ph, Pb, Pv; split; [exact R1_27|]; split; [exact R1_18 | exact R1_21]).
      destruct (Z_le_gt_dec e (ir_bits (w_r (b_w b)) + 8)) as [Le|Gt].
      + (* enough bits: to the add *)
        rewrite (proj2 (Z.leb_le _ _) Le) in MS1.
        rewrite (needbits_k_done k e (pull1 (b_w b)) ltac:(rewrite Pb; exact Le)).
        exists R1, (wbytes M (zw (NF + 32)) (Z_to_le_bytes 8 (I0 + ir_next (w_r (b_w b)) + 1))).
        split; [exact (mstepsF_trans s6a_segs RNG _ _ _ MS0 MS1)|]. split; [exact MFw|]. split; [exact AOw|].
        split; [exact HM1|]. split; [exact HV1'|]. split; [exact R1_10|]. split; [exact FR10|].
        split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
        split; [exact Ph2|]. split; [rewrite Pb; lia | exact Pin].
      + (* still too few: the have test again *)
        rewrite (proj2 (Z.leb_gt e (ir_bits (w_r (b_w b)) + 8)) ltac:(lia)) in MS1.
        specialize (IH (bset_w b (pull1 (b_w b))) I0 R1 _ e HM1 HF1 HV1'
                      ltac:(rewrite FR10 by reflexivity; exact G26) ltac:(rewrite FR10 by reflexivity; exact G19)
                      ltac:(rewrite FR10 by reflexivity; exact G13)
                      C100' He ltac:(cbn [b_w bset_w]; rewrite Pb; lia) Ph2 Pin
                      ltac:(cbn [b_w bset_w]; rewrite Pb; rewrite Nat2Z.inj_succ in Hk; lia)).
        change (b_w (bset_w b (pull1 (b_w b)))) with (pull1 (b_w b)) in IH.
        destruct (NEEDBITS_k k e (pull1 (b_w b))) as [[] w2 | w2 | rc w2]; [| | exact IH].
        * destruct IH as (R2 & M2 & MS2 & MF2 & AO2 & HM2 & HV2 & Q10 & FR2 & Es & Ec & Ep & El & Hh2 & Hb2 & Hin2).
          exists R2, M2. split; [exact (mstepsF_trans s6a_segs RNG _ _ _ MS0 (mstepsF_trans s6a_segs RNG _ _ _ MS1 MS2))|].
          split; [eapply ib_mframe_trans; [exact MFw | exact MF2]|].
          split; [exact (agree_out_trans _ _ _ _ AOw AO2)|].
          split; [exact HM2|]. split; [exact HV2|]. split; [exact Q10|].
          split; [intros q Hq; rewrite (FR2 q Hq); exact (FR10 q Hq)|].
          split; [exact Es|]. split; [exact Ec|]. split; [exact Ep|]. split; [exact El|]. split; [exact Hh2|].
          split; [exact Hb2 | exact Hin2].
        * destruct IH as (R2 & M2 & MS2 & MF2 & AO2 & HM2 & FR2 & Hz2 & El2 & Q10 & Q11 & Q1).
          exists R2, M2. split; [exact (mstepsF_trans s6a_segs RNG _ _ _ MS0 (mstepsF_trans s6a_segs RNG _ _ _ MS1 MS2))|].
          split; [eapply ib_mframe_trans; [exact MFw | exact MF2]|].
          split; [exact (agree_out_trans _ _ _ _ AOw AO2)|].
          split; [exact HM2|]. split; [fr2 FR2 FR10|].
          split; [exact Hz2|]. split; [exact El2|]. split; [exact Q10|].
          split; [exact Q11 | exact Q1].
  Qed.
End Loop.
End FXG.
