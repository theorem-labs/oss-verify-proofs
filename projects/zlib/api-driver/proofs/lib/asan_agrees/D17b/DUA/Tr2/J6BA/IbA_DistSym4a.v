(* ZIB_A, arm group LEN (g-residue,           ): the distance code's second-level decode loop over the walk's relation
   on the dsl ASan image (the twin of                ), derived by                   from IbA_LenSym4a.ds_loop2 on the
   IbA_DistSym2a/2b/2c walks, cut at the second level's have test dist_H2, entered after a miss: DECODE_k (S k) with
   DECODE2's index (ls_idx2 c, c the first level's link at i0) and need (c.bits + here.bits); a pull is
   IbA_DistSym2c.ds_pull2; a hit ends at dist_B2, no input at in()'s entry (ra = ds_R2; c.val goes to s5 across in()).
   zlib 1.4 (G, subagent of           ,           ; as unit-d's IbA_LenSym4a): IBVARS3S (a2 is a temporary here);
   s3 = &distcode's shadow address, s4 the bit count, s10 the mask, s8 c.bits, a4 c.val. Edition b: the hit post also
   keeps s6 (x22), where the link saved s4. *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.J6BP Require Import IbA_LenSp. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6BP Require Import IbA_LenSym2p. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6BP Require Import IbA_LenSym0p. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6BP Require Import IbA_LenTabp.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbCtx6a IbLib6a IbMem6a IbIn6a IbFp6a IbA_Sto6a IbA_LenTaba IbA_LenFast2a IbA_DistPre IbA_DistSym1a IbA_DistSym2a IbA_DistSym2b IbA_DistSym2c IbA_DistSym3a.
Import ListNotations.
Local Open Scope Z_scope.
#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Local Ltac fsl Hfr :=
  apply (ib_fslot _ _); [exact Hfr | unfold ib_fslots; cbn [In]; repeat (first [left; reflexivity | right])].

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.
Section Loop2.
  Variable v : ibcv.
  Hypothesis C : ibctx v.
  Variable RNG : footprint.
  Hypothesis FP : IBFP v RNG.
  Local Abbreviation S := (bc_S v). Local Abbreviation FA := (fa_of (bc_sp v)).
  Local Abbreviation NF := (bc_NF v). Local Abbreviation CP := (bc_CP v).

  Lemma ds_loop2 : forall (k : nat) (b : ibst) (I0 : Z) (R : bvmap 5 word) (M : word -> option byte) (c i0 : Z),
    IBMEM v b I0 M -> IBFIXL v R -> IBVARS3S (b_w b) R ->
    getr R 19 = zw ((S + 128) / 2 ^ 3 + 2147450880) -> getr R 20 = zw (ir_bits (w_r (b_w b))) ->
    getr R 26 = zw (Z.ones (code_bits c + code_op c)) -> getr R 24 = zw (code_bits c) ->
    getr R 14 = zw (code_val c) -> cell s6a_segs M (FA + 392) 8 (ir_left (w_r (b_w b))) ->
    is_mode (w_s (b_w b)) = LEN -> ib_cofs (is_distcode (w_s (b_w b))) ->
    c = cat (is_codes (w_s (b_w b))) (is_distcode (w_s (b_w b))) i0 -> 0 <= i0 < cext (is_distcode (w_s (b_w b))) ->
    1 <= code_op c -> code_bits c + code_op c <= 15 ->
    (forall h', 0 <= h' -> 0 <= ls_idx2 c h' < cext (is_distcode (w_s (b_w b)))
       /\ code_bits c + code_bits (cat (is_codes (w_s (b_w b))) (is_distcode (w_s (b_w b))) (ls_idx2 c h')) <= 15) ->
    0 <= ir_hold (w_r (b_w b)) < 2 ^ ir_bits (w_r (b_w b)) -> code_bits c <= ir_bits (w_r (b_w b)) < 64 ->
    (forall j, 0 <= j < ir_have (w_r (b_w b)) ->
               0 <= arr_get (ic_input (w_c (b_w b))) (ir_next (w_r (b_w b)) + j) < 256) ->
    15 < ir_bits (w_r (b_w b)) + 8 * Z.of_nat (Datatypes.S k) ->
    ir_bits (w_r (b_w b)) < code_bits c + code_bits (cat (is_codes (w_s (b_w b))) (is_distcode (w_s (b_w b)))
                                                         (ls_idx2 c (ir_hold (w_r (b_w b))))) ->
    match DECODE_k (Datatypes.S k) (is_distcode (w_s (b_w b))) (ls_idx2 c)
            (fun here => wrap32 (code_bits c + code_bits here)) (b_w b) with
    | ARun h2 w2 => exists R1 M1,
        mstepsF s6a_segs RNG (mkst R (zw dist_H2) M s6a_rom) (mkst R1 (zw dist_B2) M1 s6a_rom)
        /\ ib_mframe v M M1 /\ agree_out [(NF + 32, 8)] M M1 /\ IBMEM v (bset_w b w2) I0 M1 /\ IBFIXL v R1
        /\ IBVARS3S w2 R1
        /\ getr R1 19 = zw ((S + 128) / 2 ^ 3 + 2147450880) /\ getr R1 20 = zw (ir_bits (w_r w2))
        /\ getr R1 26 = zw (Z.ones (code_bits c + code_op c)) /\ getr R1 24 = zw (code_bits c)
        /\ getr R1 14 = zw (code_val c) /\ getr R1 22 = getr R 22
        /\ getr R1 10 = zw (ib_codeptr v (is_distcode (w_s (b_w b))) + 4 * ls_idx2 c (ir_hold (w_r w2)))
        /\ getr R1 12 = zw (code_bits h2)
        /\ cell s6a_segs M1 (FA + 392) 8 (ir_left (w_r w2))
        /\ w_s w2 = w_s (b_w b) /\ w_c w2 = w_c (b_w b)
        /\ ir_put (w_r w2) = ir_put (w_r (b_w b)) /\ ir_left (w_r w2) = ir_left (w_r (b_w b))
        /\ 0 <= ir_hold (w_r w2) < 2 ^ ir_bits (w_r w2) /\ 0 <= ir_bits (w_r w2) < 64
        /\ h2 = cat (is_codes (w_s (b_w b))) (is_distcode (w_s (b_w b))) (ls_idx2 c (ir_hold (w_r w2)))
        /\ code_bits c + code_bits h2 <= ir_bits (w_r w2)
        /\ (forall j, 0 <= j < ir_have (w_r w2) -> 0 <= arr_get (ic_input (w_c w2)) (ir_next (w_r w2) + j) < 256)
    | ALeave w2 => exists R1 M1,
        mstepsF s6a_segs RNG (mkst R (zw dist_H2) M s6a_rom) (mkst R1 (zw AddrA.f_ib_in) M1 s6a_rom)
        /\ ib_mframe v M M1 /\ agree_out [(NF + 32, 8)] M M1 /\ IBMEM v (bset_w b w2) I0 M1 /\ IBFIXL v R1
        /\ ir_have (w_r w2) = 0 /\ cell s6a_segs M1 (FA + 392) 8 (ir_left (w_r w2))
        /\ getr R1 10 = zw CP /\ getr R1 11 = zw (NF + 32) /\ getr R1 1 = zw ds_R2
    | ARet _ _ => False
    end.
  Proof using C FP.
    induction k as [|k IH];
      intros b I0 R M c i0 HM HF HV G19 G27 G20 G22 G25 C400 Hm Hcofs Ec Hi0 Hop Hbo L2 Hh Hb Hin Hk Miss.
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
    all: destruct (iba_tab_sh v C RNG M _ FP (bm_sh _ _ _ _ HM) Hcofs ltac:(lia)) as (AmA & ZA & RA & RAsh).
    all: assert (DNA : NF + 40 <= ib_codeptr v (is_distcode (w_s (b_w b)))
                       \/ ib_codeptr v (is_distcode (w_s (b_w b))) + 4 * cext (is_distcode (w_s (b_w b))) <= NF + 32)
           by (clear - DNS CNF1 Hcofs CS1; destruct (is_distcode (w_s (b_w b))) as [o| |];
               cbn [ib_codeptr cext ib_cofs] in *; unfold IB_LENFIX, IB_DISTFIX in *; lia).
    all: assert (Wm : forall h', 0 <= h' ->
                      wrap32 (code_bits c + code_bits (code_at (w_s (b_w b)) (is_distcode (w_s (b_w b))) (ls_idx2 c h')))
                      = code_bits c + code_bits (cat (is_codes (w_s (b_w b))) (is_distcode (w_s (b_w b))) (ls_idx2 c h')))
           by (intros h' Hh'; rewrite code_at_cat; apply wrap32_id;
               pose proof (code_bits_range c); pose proof (L2 h' Hh') as (_ & L2b);
               pose proof (code_bits_range (cat (is_codes (w_s (b_w b))) (is_distcode (w_s (b_w b))) (ls_idx2 c h')));
               lia).
    all: destruct (Z.eq_dec (ir_have (w_r (b_w b))) 0) as [H0|H1].
    (* no input: up to in() *)
    1, 3: rewrite decode_k_leave by (first [rewrite (Wm _ (proj1 Hh)); exact Miss | exact H0]);
          rewrite H0 in V21;
          destruct (ds_call2 RNG M R FA NF CP (code_val c) F9 V21 F23 G25 ltac:(lia) ltac:(lia) ltac:(lia)
                      ltac:(pose proof (code_val_range c); lia) ltac:(fsl Hfr) ltac:(fsl Hfr)
                      (fp_frame472 v RNG FP C))
            as (R1 & MS & R1_10 & R1_11 & R1_1 & R1_21 & FR1);
          exists R1, M; split; [exact MS|]; split; [apply ib_mframe_refl|]; split; [apply agree_out_refl|];
          split; [destruct b; exact HM|]; split; [unfold IBFIXL; rewrite !FR1 by reflexivity; exact HF|];
          split; [exact H0|]; split; [exact C400|];
          split; [exact R1_10|]; split; [exact R1_11 | exact R1_1].
    all: rewrite decode_k_pull by (first [rewrite (Wm _ (proj1 Hh)); exact Miss | exact H1]).
    all: change (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6BP.IbLib6p.pull1 (b_w b)) with (pull1 (b_w b)).
    all: assert (Hb40 : 0 <= ir_bits (w_r (b_w b)) <= 40) by (rewrite ?Nat2Z.inj_succ in Hk; cbn [Z.of_nat] in Hk;
           pose proof (code_bits_range (cat (is_codes (w_s (b_w b))) (is_distcode (w_s (b_w b)))
                                         (ls_idx2 c (ir_hold (w_r (b_w b))))));
           pose proof (code_bits_range c); pose proof (L2 _ (proj1 Hh)) as (_ & L2b); lia).
    all: assert (Hhv : 0 < ir_have (w_r (b_w b)) < 2 ^ 31)
           by (pose proof (bm_inrng _ _ _ _ HM) as (Hv0 & Hv1); pose proof (bx_INP v C) as (CI1 & CI2 & CI3);
               pose proof (bx_NIN v C) as (CN1 & CN2 & CN3 & CN4); lia).
    all: destruct (ib_inbuf v C RNG FP b I0 M HM ltac:(lia)) as (P & L & HP & HL & HPL & HPx & HPx2 & DPN & AmP & Zp & Rp & Rpsh).
    all: destruct (ds_have2 RNG M R (ir_have (w_r (b_w b))) V21 Hhv) as (R0 & MS0 & FR0).
    all: assert (HF0 : IBFIXL v R0) by (unfold IBFIXL; rewrite !FR0; exact HF).
    all: assert (G19' : getr R0 19 = zw ((S + 128) / 2 ^ 3 + 2147450880)) by (rewrite FR0; exact G19).
    all: assert (G27' : getr R0 20 = zw (ir_bits (w_r (b_w b)))) by (rewrite FR0; exact G27).
    all: assert (G20' : getr R0 26 = zw (Z.ones (code_bits c + code_op c))) by (rewrite FR0; exact G20).
    all: assert (G22' : getr R0 24 = zw (code_bits c)) by (rewrite FR0; exact G22).
    all: assert (G25' : getr R0 14 = zw (code_val c)) by (rewrite FR0; exact G25).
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
    all: assert (Hix : 0 <= ls_idx2 c (ir_hold (w_r (b_w b)) + arr_get (ic_input (w_c (b_w b))) (ir_next (w_r (b_w b)))
                                                     * 2 ^ ir_bits (w_r (b_w b))) < cext (is_distcode (w_s (b_w b))))
           by (rewrite <- Ph; exact (proj1 (L2 _ (proj1 Ph2)))).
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
    all: subst c.
    all: pose proof (code_bits_range (cat (is_codes (w_s (b_w b))) (is_distcode (w_s (b_w b))) i0)) as CB1.
    all: pose proof (code_bits_range (cat (is_codes (w_s (b_w b))) (is_distcode (w_s (b_w b)))
                       (ls_idx2 (cat (is_codes (w_s (b_w b))) (is_distcode (w_s (b_w b))) i0)
                          (ir_hold (w_r (b_w b)) + arr_get (ic_input (w_c (b_w b))) (ir_next (w_r (b_w b)))
                                                   * 2 ^ ir_bits (w_r (b_w b)))))) as CB2.
    all: destruct (Z_le_gt_dec (code_bits (cat (is_codes (w_s (b_w b))) (is_distcode (w_s (b_w b))) i0)
                                + code_bits (cat (is_codes (w_s (b_w b))) (is_distcode (w_s (b_w b)))
                                   (ls_idx2 (cat (is_codes (w_s (b_w b))) (is_distcode (w_s (b_w b))) i0)
                                      (ir_hold (w_r (b_w b)) + arr_get (ic_input (w_c (b_w b)))
                                                                (ir_next (w_r (b_w b))) * 2 ^ ir_bits (w_r (b_w b))))))
                               (ir_bits (w_r (b_w b)) + 8)) as [Hit|Miss'].
    (* a hit after the byte (one trip left, or more) *)
    1, 3: destruct (ds_pull2 M R0 FA NF S (ib_codeptr v (is_distcode (w_s (b_w b)))) (cext (is_distcode (w_s (b_w b)))) i0
                      (ir_hold (w_r (b_w b))) (ir_bits (w_r (b_w b))) (ir_have (w_r (b_w b)))
                      (I0 + ir_next (w_r (b_w b))) (arr_get (ic_input (w_c (b_w b))) (ir_next (w_r (b_w b)))) P L
                      (cat (is_codes (w_s (b_w b))) (is_distcode (w_s (b_w b)))) RNG
                      F9' F23' F24' G19' V26' V18' G27' V21' G20' G22' G25' ltac:(lia) ltac:(lia) ltac:(lia) TA0 TAn
                      ltac:(pose proof (code_bits_range (cat (is_codes (w_s (b_w b))) (is_distcode (w_s (b_w b))) i0)); lia)
                      Hbo Hh Hb40 Hhv Hby ltac:(lia) HP HL HPL ltac:(lia) DPN DNS DNA DNF AmF Am_N Am_S AmA AmP
                      ZS ZA Zp (bm_next _ _ _ _ HM) Cby ltac:(fsl Hfr) C104 TAB
                      ltac:(intros x Hx; apply (bm_map_N _ _ _ _ HM); unfold IB_NFR; lia)
                      (fp_frame472 v RNG FP C) (fp_S v RNG FP) (fp_shS v RNG FP C) RA RAsh (fp_nfslot v RNG FP) Rp Rpsh
                      true Hit)
            as (R1 & MS1 & R1_26 & R1_18 & R1_27 & R1_21 & R1_10 & R1_12 & FR1);
          first [rewrite decode_k_zero
                | rewrite decode_k_hit by (rewrite code_at_cat; change (w_s (pull1 (b_w b))) with (w_s (b_w b));
                                           rewrite Ph, Pb, wrap32_id;
                                           [exact Hit | pose proof (L2 _ (proj1 Ph2)) as (_ & L2b);
                                                        rewrite Ph in L2b;
                                                        pose proof (code_bits_range (cat (is_codes (w_s (b_w b)))
                                                                                         (is_distcode (w_s (b_w b))) i0));
                                                        lia])];
          rewrite code_at_cat; change (w_s (pull1 (b_w b))) with (w_s (b_w b));
          exists R1, (wbytes M (zw (NF + 32)) (Z_to_le_bytes 8 (I0 + ir_next (w_r (b_w b)) + 1)));
          split; [exact (mstepsF_trans s6a_segs RNG _ _ _ MS0 MS1)|]; split; [exact MFw|]; split; [exact AOw|]; split; [exact HM1|];
          split; [unfold IBFIXL; rewrite !FR1 by reflexivity; exact HF0|];
          split; [apply HV1; [exact R1_26 | exact R1_18 | exact R1_21]|];
          split; [rewrite FR1 by reflexivity; exact G19'|]; split; [rewrite Pb; exact R1_27|];
          split; [rewrite FR1 by reflexivity; exact G20'|]; split; [rewrite FR1 by reflexivity; exact G22'|];
          split; [rewrite FR1 by reflexivity; exact G25'|];
          split; [rewrite FR1 by reflexivity; apply FR0|];
          split; [rewrite Ph; exact R1_10|]; split; [rewrite Ph; exact R1_12|];
          split; [exact C400'|];
          split; [reflexivity|]; split; [reflexivity|]; split; [reflexivity|]; split; [reflexivity|];
          split; [exact Ph2|]; split; [rewrite Pb; lia|]; split; [reflexivity|];
          split; [rewrite Ph, Pb; exact Hit | exact Pin].
    (* one trip left and still a miss: impossible, c.bits + here.bits <= 15 < bits + 8 *)
    - exfalso. rewrite ?Nat2Z.inj_succ in Hk. cbn [Z.of_nat] in Hk.
      pose proof (L2 _ (proj1 Ph2)) as (_ & L2b). rewrite Ph in L2b. lia.
    (* more trips and still a miss: the have test again, then the trips left *)
    - apply Z.gt_lt in Miss'.
      destruct (ds_pull2 M R0 FA NF S (ib_codeptr v (is_distcode (w_s (b_w b)))) (cext (is_distcode (w_s (b_w b)))) i0
                  (ir_hold (w_r (b_w b))) (ir_bits (w_r (b_w b))) (ir_have (w_r (b_w b)))
                  (I0 + ir_next (w_r (b_w b))) (arr_get (ic_input (w_c (b_w b))) (ir_next (w_r (b_w b)))) P L
                  (cat (is_codes (w_s (b_w b))) (is_distcode (w_s (b_w b)))) RNG
                  F9' F23' F24' G19' V26' V18' G27' V21' G20' G22' G25' ltac:(lia) ltac:(lia) ltac:(lia) TA0 TAn
                  ltac:(pose proof (code_bits_range (cat (is_codes (w_s (b_w b))) (is_distcode (w_s (b_w b))) i0)); lia)
                      Hbo Hh Hb40 Hhv Hby ltac:(lia) HP HL HPL ltac:(lia) DPN DNS DNA DNF AmF Am_N Am_S AmA AmP
                  ZS ZA Zp (bm_next _ _ _ _ HM) Cby ltac:(fsl Hfr) C104 TAB
                  ltac:(intros x Hx; apply (bm_map_N _ _ _ _ HM); unfold IB_NFR; lia)
                  (fp_frame472 v RNG FP C) (fp_S v RNG FP) (fp_shS v RNG FP C) RA RAsh (fp_nfslot v RNG FP) Rp Rpsh
                  false Miss')
        as (R1 & MS1 & R1_26 & R1_18 & R1_27 & R1_21 & R1_10 & R1_12 & FR1).
      assert (HF1 : IBFIXL v R1) by (unfold IBFIXL; rewrite !FR1 by reflexivity; exact HF0).
      assert (HV1' : IBVARS3S (pull1 (b_w b)) R1) by (apply HV1; [exact R1_26 | exact R1_18 | exact R1_21]).
      specialize (IH (bset_w b (pull1 (b_w b))) I0 R1 _ (cat (is_codes (w_s (b_w b))) (is_distcode (w_s (b_w b))) i0) i0
                    HM1 HF1 HV1'
                    ltac:(rewrite FR1 by reflexivity; exact G19') ltac:(cbn [b_w bset_w]; rewrite Pb; exact R1_27)
                    ltac:(rewrite FR1 by reflexivity; exact G20') ltac:(rewrite FR1 by reflexivity; exact G22')
                    ltac:(rewrite FR1 by reflexivity; exact G25') C400' Hm Hcofs eq_refl Hi0 Hop Hbo L2 Ph2
                    ltac:(cbn [b_w bset_w]; rewrite Pb; lia) Pin
                    ltac:(cbn [b_w bset_w]; rewrite Pb; rewrite !Nat2Z.inj_succ in Hk |- *; lia)
                    ltac:(cbn [b_w bset_w]; change (w_s (pull1 (b_w b))) with (w_s (b_w b)); rewrite Ph, Pb;
                          exact Miss')).
      change (b_w (bset_w b (pull1 (b_w b)))) with (pull1 (b_w b)) in IH.
      change (w_s (pull1 (b_w b))) with (w_s (b_w b)) in IH.
      change (w_c (pull1 (b_w b))) with (w_c (b_w b)) in IH.
      destruct (DECODE_k (Datatypes.S k) (is_distcode (w_s (b_w b)))
                  (ls_idx2 (cat (is_codes (w_s (b_w b))) (is_distcode (w_s (b_w b))) i0))
                  (fun here => wrap32 (code_bits (cat (is_codes (w_s (b_w b))) (is_distcode (w_s (b_w b))) i0)
                                       + code_bits here))
                  (pull1 (b_w b))) as [h2 w2 | w2 | rc w2]; [| | exact IH].
      + destruct IH as (R2 & M2 & MS2 & MF2 & AO2 & HM2 & HF2 & HV2 & Q19 & Q27 & Q20 & Q22 & Q25 & QS & Q10 & Q12 & Q400 & Es
                        & Ec' & Ep & El & Hh2 & Hb2 & Eh2 & Hcb2 & Hin2).
        exists R2, M2. split; [exact (mstepsF_trans s6a_segs RNG _ _ _ MS0 (mstepsF_trans s6a_segs RNG _ _ _ MS1 MS2))|].
        split; [eapply ib_mframe_trans; [exact MFw | exact MF2]|].
        split; [exact (agree_out_trans _ _ _ _ AOw AO2)|].
        split; [exact HM2|]. split; [exact HF2|]. split; [exact HV2|]. split; [exact Q19|]. split; [exact Q27|].
        split; [exact Q20|]. split; [exact Q22|]. split; [exact Q25|].
        split; [rewrite QS, FR1 by reflexivity; apply FR0|]. split; [exact Q10|]. split; [exact Q12|].
        split; [exact Q400|]. split; [exact Es|]. split; [exact Ec'|]. split; [exact Ep|]. split; [exact El|].
        split; [exact Hh2|]. split; [exact Hb2|]. split; [exact Eh2|]. split; [exact Hcb2 | exact Hin2].
      + destruct IH as (R2 & M2 & MS2 & MF2 & AO2 & HM2 & HF2 & Hz2 & Q400 & Q10 & Q11 & Q1).
        exists R2, M2. split; [exact (mstepsF_trans s6a_segs RNG _ _ _ MS0 (mstepsF_trans s6a_segs RNG _ _ _ MS1 MS2))|].
        split; [eapply ib_mframe_trans; [exact MFw | exact MF2]|].
        split; [exact (agree_out_trans _ _ _ _ AOw AO2)|].
        split; [exact HM2|]. split; [exact HF2|]. split; [exact Hz2|]. split; [exact Q400|].
        split; [exact Q10|]. split; [exact Q11 | exact Q1].
  Qed.
End Loop2.
End FXG.
