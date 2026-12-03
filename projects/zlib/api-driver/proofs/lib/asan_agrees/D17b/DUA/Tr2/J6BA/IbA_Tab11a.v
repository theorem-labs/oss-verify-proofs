(* ZIB_A, arm group TABLE (       ,           ): the ASan twin of                 TABLE's zero fill over the walk's
   relation, on IbA_Tab5a's walks: from the order loop's exit (olx at tab_X, +0xa88) to the CODES table's call site
   (ttr at tab_C, +0xb54), against lenlens_while2. The C keeps the old have at state + 140 while it fills and stores 19
   at the end (+0xb3c); the model counts have up to 19. ASan's fill head (+0xacc) has a0 = s9 = &order[j], a1 = j + 1,
   s3 = &nlen.
   zlib 1.4 (                       ): the exit is +0xa14, the fill head +0xa58, the call site +0xae0; s8 = &codes
   (from frame 80) through the fill; put lives in frame 296 (IbA_Tab8a's IBVARS3); s3 = have's shadow address. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbFp6a IbA_TabFp.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState Inftrees InflateFast InflateArms InfBack.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require DAImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Segs6a ShadowE1 ShadowSym.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.J6S Require Import InflMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require ZArmsGen.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbCtx6a IbLib6a IbMem6a IbPull6a IbIn6a IbA_Tab0a IbA_TabMa IbA_TabM2a IbA_TabM3a IbA_Tab1a IbA_Tab2a IbA_Tab3a IbA_Tab4a IbA_Tab5a IbA_Tab8a IbA_Tab9a.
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

(* the frame of one more store on a memory named by a set variable *)
Ltac tb_mf1 :=
  split; [intros ? ?; apply wbytes_grows; assumption|];
  intros ? ? ? ? ? ? ? ? ?; rewrite wbytes_inside; rewrite ?length_Z_to_le_bytes; first [reflexivity | tb_zl].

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

Section Fill.
  Variable v : ibcv.
  Hypothesis C : ibctx v.
  Variable RNG : footprint.
  Hypothesis FP : IBFP v RNG.
  Local Abbreviation FA := (fa_of (bc_sp v)).
  Local Abbreviation S := (bc_S v).

  (* what every point after the order loop keeps (zlib 1.4): s3 = have's shadow address, left in frame 392, put in
     frame 296, the walk's ranges (1.3.1: s4 = &have too) *)
  Definition tkeep (w : iw) (R : bvmap 5 word) (M : word -> option byte) : Prop :=
    let r := w_r w in
    getr R 19 = zw ((S + 156) / 2 ^ 3 + 2147450880)
    /\ cell s6a_segs M (FA + 392) 8 (ir_left r) /\ tfr v M /\ 0 <= ir_left r < 2 ^ 63
    /\ cell s6a_segs M (FA + 296) 8 (bc_W v + ir_put r)
    /\ 0 <= ir_bits r < 64 /\ 0 <= ir_hold r < 2 ^ ir_bits r
    /\ (forall j, 0 <= j < ir_have r -> 0 <= arr_get (ic_input (w_c w)) (ir_next r + j) < 256).

  (** the fill loop's head (tab_F, at have = j); state + 140 still holds the order loop's count nc *)
  Definition zfr (bx : ibst) (I0 : Z) (R : bvmap 5 word) (M : word -> option byte) (nc : Z) : Prop :=
    let s := w_s (b_w bx) in
    IBMEM v bx I0 M /\ IBFIX v R /\ IBVARS3 (b_w bx) R /\ tkeep (b_w bx) R M
    /\ getr R 10 = zw (IB_ORDER + 2 * is_have s) /\ getr R 26 = zw (IB_ORDER + 2 * is_have s)
    /\ getr R 11 = zw (is_have s + 1) /\ getr R 24 = zw (S + 1384)
    /\ cell s6a_segs M (S + 144) 4 (is_ncode s) /\ cell s6a_segs M (S + 148) 4 (is_nlen s)
    /\ cell s6a_segs M (S + 152) 4 (is_ndist s) /\ cell s6a_segs M (S + 156) 4 nc
    /\ 0 <= is_have s < 19 /\ lens7 s /\ arr_len (is_lens s) = 320.

  (** the CODES call site (tab_C): have = 19 everywhere, s8 = &codes (zlib 1.4; 1.3.1: a2 = &codes, s8 = &nlen) *)
  Definition ttr (bx : ibst) (I0 : Z) (R : bvmap 5 word) (M : word -> option byte) : Prop :=
    let s := w_s (b_w bx) in
    IBMEM v bx I0 M /\ IBFIX v R /\ IBVARS3 (b_w bx) R /\ tkeep (b_w bx) R M /\ tcells v s M /\ is_have s = 19
    /\ lens7 s /\ getr R 24 = zw (S + 1384).

  (** one fill trip's store over the relation *)
  Lemma zf_mem : forall (bx : ibst) (I0 : Z) (M : word -> option byte) (w : iw),
    IBMEM v (bset_w bx w) I0 M -> 0 <= is_have (w_s w) < 19 ->
    IBMEM v (bset_w bx (ll2_w w)) I0
      (wbytes M (zw (S + 168 + arr_get order_a (is_have (w_s w)) * 2 ^ 1)) (Z_to_le_bytes 2 0)).
  Proof.
    intros bx I0 M w HM Hh.
    pose proof (bx_S v C) as (CS1 & CS2 & CS3).
    pose proof (ib_order_range _ Hh) as Ho.
    pose proof (ibmem_sf v _ _ _ HM) as SF. rewrite b_w_bset in SF.
    pose proof (sf_lens v C (w_s w) M (arr_get order_a (is_have (w_s w))) 0 SF ltac:(lia) ltac:(lia)) as SF2.
    replace (zw (S + 168 + arr_get order_a (is_have (w_s w)) * 2 ^ 1))
      with (zw (S + 168 + 2 * arr_get order_a (is_have (w_s w)))) by (f_equal; lia).
    assert (SF3 : ib_sfields v (w_s (ll2_w w))
                    (wbytes M (zw (S + 168 + 2 * arr_get order_a (is_have (w_s w)))) (Z_to_le_bytes 2 0)))
      by (unfold ll2_w; cbn [w_s]; change (wrap16 0) with 0; exact SF2).
    pose proof (ibmem_sw1 v C (bset_w bx w) (ll2_w w) I0 M (S + 168 + 2 * arr_get order_a (is_have (w_s w)))
                  (Z_to_le_bytes 2 0) HM ltac:(lia) ltac:(tb_len) SF3 eq_refl eq_refl eq_refl eq_refl) as H.
    rewrite bset_w_twice in H. exact H.
  Qed.

  (** the fill loop: from have = 19 - n to 19 *)
  Lemma tab_zloop : forall (n : nat) (bx : ibst) (I0 : Z) (R : bvmap 5 word) (M : word -> option byte) (nc : Z) (k : nat),
    zfr bx I0 R M nc -> is_have (w_s (b_w bx)) = 19 - Z.of_nat n -> (1 <= n)%nat -> (n <= k)%nat ->
    match lenlens_while2 k (b_w bx) with
    | ARun _ w1 => exists R1 M1, mstepsF s6a_segs RNG (mkst R (zw tab_F) M s6a_rom) (mkst R1 (zw tab_C) M1 s6a_rom)
        /\ ib_mframe v M M1 /\ ttr (bset_w bx w1) I0 R1 M1
    | _ => False
    end.
  Proof.
    fp_ctx v C RNG FP.
    induction n as [|n IH]; intros bx I0 R M nc k HZ Hh Hn Hk; [lia|].
    pose proof HZ as (HM & HF & HV & HK & G10 & G25 & G11 & G19 & T128 & T132 & T136 & T140 & Hhh & HL7 & HLl).
    pose proof HK as (K22 & KL & KT & Klf & KP & Kb & Kh & Kin).
    pose proof (bx_sp v C) as (Csp1 & Csp2 & Csp3 & Csp4). pose proof (bx_S v C) as (CS1 & CS2 & CS3).
    pose proof (bx_am v C) as (Am_C & Am_F & Am_N & Am_Z & Am_S & _).
    pose proof (fa_of_bounds (bc_sp v)) as (Fa1 & Fa2). pose proof (bx_o_S v C) as OS. unfold IB_SAVE in *.
    assert (S47 : S + 7176 <= 2 ^ 47) by (clear - Am_S; unfold amem_rng, SHB, HIGHMEM_LO in Am_S; lia).
    assert (DS : S + 7176 <= FA \/ FA + 472 <= S).
    { assert (P : forall x, S <= x < S + 7176 -> ~ (FA <= x < FA + (bc_sp v - FA))).
      { intros x Hx. pose proof (proj1 (proj2 (bx_d_sS v C x Hx))) as H. lia. }
      pose proof (ptw_iv S 7176 FA (bc_sp v - FA) ltac:(lia) ltac:(lia) P). lia. }
    pose proof HF as (F2 & F8 & F9 & F23 & F24 & F3 & F4 & F20). pose proof HV as (V26 & V18 & V21).
    pose proof (bm_fr _ _ _ _ HM) as Hfr.
    pose proof (bm_sh _ _ _ _ HM) as (_ & _ & ZS & _ & _ & _ & _ & _ & _ & _ & ZO & _).
    pose proof (bm_rod _ _ _ _ HM) as RC.
    assert (C440 : cell s6a_segs M (FA + 440) 8 (S + 168)) by tb_fs.
    assert (WL : forall x : word, S + 168 <= bv_unsigned x < S + 206 -> M x <> None)
      by (intros y Hy; apply (bm_map_S _ _ _ _ HM); lia).
    assert (HMw : IBMEM v (bset_w bx (b_w bx)) I0 M) by (rewrite bset_w_self; exact HM).
    set (w := b_w bx) in *. set (j := is_have (w_s w)) in *.
    pose proof (ib_order_range j ltac:(lia)) as Ho.
    destruct k as [|k]; [lia|].
    rewrite (ll2_trip0 k w ltac:(apply Z.ltb_lt; lia)).
    pose proof (zf_mem bx I0 M w HMw ltac:(lia)) as HM1.
    destruct (order_shadow_at M j ZO ltac:(lia)) as (kk & Hkk & Hok & Rk).
    assert (Hj1 : is_have (w_s (ll2_w w)) = j + 1) by (unfold ll2_w; cbn [w_s is_have iset_have]; apply wrap32_id; lia).
    destruct (lens7_ll2 w HLl ltac:(lia) HL7) as (HL7' & HLl').
    set (Mz := wbytes M (zw (S + 168 + arr_get order_a j * 2 ^ 1)) (Z_to_le_bytes 2 0)) in *.
    assert (HMz : IBMEM v (bset_w bx (ll2_w w)) I0 Mz) by exact HM1.
    assert (MFz : ib_mframe v M Mz) by (subst Mz; tb_mf).
    assert (Cz : forall a x, S + 144 <= a -> a + 4 <= S + 160 -> cell s6a_segs M a 4 x -> cell s6a_segs Mz a 4 x)
      by (intros a x H1 H2 Cx; subst Mz; apply cell_write_other; [exact Cx | ..]; tb_len).
    assert (HK1 : forall R1 : bvmap 5 word, getr R1 19 = getr R 19 -> tkeep (ll2_w w) R1 Mz).
    { intros R1 E22. unfold tkeep. cbv zeta. cbn [ll2_w w_r w_c].
      split; [rewrite E22; exact K22|].
      split; [subst Mz; apply cell_write_other; [exact KL | ..]; tb_len|]. split; [subst Mz; apply (tfr_w v C); [exact KT | tb_len ..]|].
      split; [exact Klf|]. split; [subst Mz; apply cell_write_other; [exact KP | ..]; tb_len|].
      split; [exact Kb|]. split; [exact Kh | exact Kin]. }
    destruct (Z_lt_le_dec (j + 1) 19) as [Lt|Ge].
    - (* back to the head *)
      destruct (tab_f_trip M R FA S j F9 G10 G25 G11 F24 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ZS RC C440 WL RNG FpF FpS FpSs FpO FpOs
                  kk Hkk Hok Rk Lt) as (R1 & MS & R1_10 & R1_25 & R1_11 & FR1).
      assert (HZ1 : zfr (bset_w bx (ll2_w w)) I0 R1 Mz nc).
      { unfold zfr. rewrite b_w_bset, Hj1.
        split; [exact HM1|]. split; [unfold IBFIX; rewrite !FR1 by reflexivity; exact HF|].
        split; [unfold IBVARS3; cbn [ll2_w w_r]; rewrite !FR1 by reflexivity; exact HV|].
        split; [apply HK1; apply FR1; reflexivity|].
        split; [exact R1_10|]. split; [exact R1_25|]. split; [exact R1_11|].
        split; [rewrite FR1 by reflexivity; exact G19|].
        split; [apply Cz; [lia | lia | exact T128]|]. split; [apply Cz; [lia | lia | exact T132]|].
        split; [apply Cz; [lia | lia | exact T136]|]. split; [apply Cz; [lia | lia | exact T140]|].
        split; [lia|]. split; [exact HL7' | exact HLl']. }
      specialize (IH (bset_w bx (ll2_w w)) I0 R1 Mz nc k HZ1 ltac:(rewrite b_w_bset, Hj1; lia) ltac:(lia) ltac:(lia)).
      rewrite b_w_bset in IH.
      destruct (lenlens_while2 k (ll2_w w)) as [[] w2 | w2 | rc w2]; [| exact IH | exact IH].
      destruct IH as (R2 & M2 & MS2 & MF2 & HT2). exists R2, M2.
      split; [exact (mstepsF_trans s6a_segs RNG _ _ _ MS MS2)|].
      split; [eapply (ib_mframe_trans v); [exact MFz | exact MF2]|]. rewrite bset_w_twice in HT2. exact HT2.
    - (* the last slot: have = 19 stored, on to the call *)
      assert (E19 : j + 1 = 19) by lia.
      destruct (tab_f_last M R FA S j F9 G10 G25 G11 F24 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ZS RC C440 WL RNG FpF FpS FpSs FpO FpOs
                  kk Hkk Hok Rk E19) as (R1 & MS & FR1).
      pose proof (bm_sh _ _ _ _ HMz) as (_ & _ & ZS1 & _).
      pose proof (bm_fr _ _ _ _ HMz) as Hfr1.
      assert (C384 : cell s6a_segs Mz (FA + 384) 8 (S + 156)) by tb_fs.
      assert (WS : forall x : word, S + 156 <= bv_unsigned x < S + 160 -> Mz x <> None)
        by (intros y Hy; apply (bm_map_S _ _ _ _ HMz); lia).
      destruct (tab_fe RNG Mz R1 FA S ltac:(rewrite FR1 by reflexivity; exact F9) ltac:(rewrite FR1 by reflexivity; exact K22)
                  ltac:(lia) ltac:(lia) CS3 DS ZS1 C384 WS FpF FpS FpSs)
        as (R2 & MS2 & FR2).
      assert (Ex : lenlens_while2 k (ll2_w w) = ARun tt (ll2_w w)).
      { destruct k as [|k]; [reflexivity|]. apply ll2_exit0. apply Z.ltb_ge. lia. }
      rewrite Ex. exists R2, (wbytes Mz (zw (S + 156)) (Z_to_le_bytes 4 19)).
      split; [exact (mstepsF_trans s6a_segs RNG _ _ _ MS MS2)|].
      split; [eapply (ib_mframe_trans v); [exact MFz | tb_mf1]|].
      unfold ttr. rewrite b_w_bset.
      split; [apply (ibmem_sfree_a v C); [exact HMz | lia | tb_len]|].
      split; [unfold IBFIX; rewrite !FR2, !FR1 by reflexivity; exact HF|].
      split; [unfold IBVARS3; cbn [ll2_w w_r]; rewrite !FR2, !FR1 by reflexivity; exact HV|].
      split.
      { pose proof (HK1 R1 ltac:(apply FR1; reflexivity)) as (L22 & LL & LT & Llf & LP & Lr).
        unfold tkeep. cbv zeta. rewrite !FR2 by reflexivity.
        split; [exact L22|].
        split; [apply cell_write_other; [exact LL | ..]; tb_len|]. split; [apply (tfr_w v C); [exact LT | tb_len ..]|].
        split; [exact Llf|]. split; [apply cell_write_other; [exact LP | ..]; tb_len | exact Lr]. }
      split.
      { unfold tcells. cbn [ll2_w w_s is_ncode is_nlen is_ndist is_have iset_have iset_lens]. rewrite wrap32_id by lia.
        fold j. replace (j + 1) with 19 by lia.
        split; [apply cell_write_other; [apply Cz; [lia | lia | exact T128] | ..]; tb_len|].
        split; [apply cell_write_other; [apply Cz; [lia | lia | exact T132] | ..]; tb_len|].
        split; [apply cell_write_other; [apply Cz; [lia | lia | exact T136] | ..]; tb_len|].
        apply cell_write_same; lia. }
      split; [rewrite Hj1; lia|]. split; [exact HL7'|].
      rewrite FR2, FR1 by reflexivity; exact G19.
  Qed.

  (** from the order loop's exit to the call site *)
  Lemma tab_fill : forall (bx : ibst) (I0 : Z) (R : bvmap 5 word) (M : word -> option byte),
    olx v bx I0 R M -> lens7 (w_s (b_w bx)) -> arr_len (is_lens (w_s (b_w bx))) = 320 ->
    match lenlens_while2 19 (b_w bx) with
    | ARun _ w1 => exists R1 M1, mstepsF s6a_segs RNG (mkst R (zw tab_X) M s6a_rom) (mkst R1 (zw tab_C) M1 s6a_rom)
        /\ ib_mframe v M M1 /\ ttr (bset_w bx w1) I0 R1 M1
    | _ => False
    end.
  Proof.
    fp_ctx v C RNG FP.
    intros bx I0 R M (HM & HF & HV & HT & CL & TF & Hlf & CP & Eh & Hnc & G11 & G25 & G22 & G20 & Hb & Hho & Hin) HL7 HLl.
    pose proof (bx_sp v C) as (Csp1 & Csp2 & Csp3 & Csp4). pose proof (bx_S v C) as (CS1 & CS2 & CS3).
    pose proof (bx_am v C) as (Am_C & Am_F & Am_N & Am_Z & Am_S & _).
    pose proof (fa_of_bounds (bc_sp v)) as (Fa1 & Fa2). unfold IB_SAVE in *.
    assert (S47 : S + 7176 <= 2 ^ 47) by (clear - Am_S; unfold amem_rng, SHB, HIGHMEM_LO in Am_S; lia).
    pose proof HF as (F2 & F8 & F9 & F23 & F24 & F3 & F4 & F20).
    pose proof (bm_fr _ _ _ _ HM) as Hfr.
    assert (C80 : cell s6a_segs M (FA + 80) 8 (S + 1384)) by tb_fs.
    assert (HK : tkeep (b_w bx) R M).
    { unfold tkeep. split; [exact G22|]. split; [exact CL|]. split; [exact TF|]. split; [exact Hlf|]. split; [exact CP|].
      split; [exact Hb|]. split; [exact Hho | exact Hin]. }
    destruct (Z.eq_dec (is_ncode (w_s (b_w bx))) 19) as [N19|N18].
    - (* have = 19 already *)
      rewrite Eh, N19 in G11.
      destruct (tab_x_skip RNG M R FA S F9 G11 ltac:(lia) ltac:(lia) C80 FpF FpS FpSs) as (R1 & MS & R1_24 & FR1).
      rewrite (ll2_exit0 18 (b_w bx) ltac:(apply Z.ltb_ge; lia)).
      exists R1, M. split; [exact MS|]. split; [apply ib_mframe_refl|].
      unfold ttr. rewrite b_w_bset, bset_w_self.
      split; [exact HM|]. split; [unfold IBFIX; rewrite !FR1 by reflexivity; exact HF|].
      split; [unfold IBVARS3; rewrite !FR1 by reflexivity; exact HV|].
      split; [unfold tkeep; cbv zeta; rewrite !FR1 by reflexivity; exact HK|].
      split; [exact HT|]. split; [lia|]. split; [exact HL7|].
      exact R1_24.
    - (* the fill from have = ncode *)
      pose proof HT as (T128 & T132 & T136 & T140).
      destruct (tab_x_fill RNG M R FA S (is_ncode (w_s (b_w bx))) F9 ltac:(rewrite <- Eh; exact G11) G25 ltac:(lia)
                  ltac:(lia) ltac:(lia) C80 FpF FpS FpSs)
        as (R1 & MS & R1_10 & R1_25 & R1_11 & R1_19 & FR1).
      assert (HZ : zfr (bset_w bx (b_w bx)) I0 R1 M (is_ncode (w_s (b_w bx)))).
      { unfold zfr. rewrite b_w_bset, bset_w_self, Eh.
        split; [exact HM|]. split; [unfold IBFIX; rewrite !FR1 by reflexivity; exact HF|].
        split; [unfold IBVARS3; rewrite !FR1 by reflexivity; exact HV|].
        split; [unfold tkeep; cbv zeta; rewrite !FR1 by reflexivity; exact HK|].
        split; [exact R1_10|]. split; [exact R1_25|]. split; [exact R1_11|]. split; [exact R1_19|].
        split; [exact T128|]. split; [exact T132|]. split; [exact T136|]. split; [rewrite Eh in T140; exact T140|].
        split; [lia|]. split; [exact HL7 | exact HLl]. }
      pose proof (tab_zloop (Z.to_nat (19 - is_ncode (w_s (b_w bx)))) (bset_w bx (b_w bx)) I0 R1 M
                    (is_ncode (w_s (b_w bx))) 19 HZ ltac:(rewrite b_w_bset; lia) ltac:(lia) ltac:(lia)) as ZL.
      rewrite b_w_bset in ZL.
      destruct (lenlens_while2 19 (b_w bx)) as [[] w1 | w1 | rc w1]; [| exact ZL | exact ZL].
      destruct ZL as (R2 & M2 & MS2 & MF2 & HT2). exists R2, M2.
      split; [exact (mstepsF_trans s6a_segs RNG _ _ _ MS MS2)|]. split; [exact MF2|].
      rewrite bset_w_twice in HT2. exact HT2.
  Qed.
End Fill.
End FXG.
