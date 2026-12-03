(* ZIB_A, arm group LEN (g-residue,           ): one trip of MATCH's copy loop with room left, over the walk's relation
   on the dsl ASan image (the twin of                    ). From the trip's head dk_H (s6 = left, a1 = put): frame 400
   := left (IbA_DistCopy1a.dk_go), path A or B (dk_pathA / dk_pathB: length := length - cp, IbWin6a.ibmem_lenst), then
   the byte loop and the trip's end (dk_rest, over IbA_DistCopy4a.dk_tail). DKH is what the loop keeps at dk_H (s4 and
   s9 are reloaded by the distance decode, so IBFIX holds); dk_post is what a trip gives.
   zlib 1.4 (G, subagent of           ,           ): at dk_H s3 (x19) = left and a2 (x12) = put (dkh_put); s10 (x26)
   is the in() pointer; the other registers are IbA_Sto6a.IBVARS3S; s4 (x20) holds the shadow address of
   state->length (dkh_s4; 1.3.1: a frame slot). dk_go writes left to frame 392. A trip's end stores no put (it stays
   in a2); when length reaches 0 the dispatch's rejoin has written left to frame 392, and dk_post gives that cell
   (IbCtx6a.ib_arm_post's BOk asks it at 1.4). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState InflateArms InfBack.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Segs6a ShadowE1.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require ZArmsGen.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbCtx6a IbLib6a IbRt6a IbMem6a IbIn6a IbWin6a IbFp6a IbA_Sto6a IbA_DistCopy1a IbA_DistCopy2a IbA_DistCopy3a IbA_DistCopy4a IbA_DistCopy5a.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Local Ltac pickr k :=
  lazymatch k with
  | 0 => left | 1 => right; left | 2 => right; right; left | 3 => do 3 right; left | 4 => do 4 right; left
  | 5 => do 5 right; left | 6 => do 6 right; left | 7 => do 7 right
  end.
Local Ltac mfr k :=
  apply ib_mframe_w; rewrite ?length_Z_to_le_bytes; [lia | lia | intros ? ?; pickr k; lia].
Local Ltac fsl Hfr :=
  apply (ib_fslot _ _); [exact Hfr | unfold ib_fslots; cbn [In]; repeat (first [left; reflexivity | right])].

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.
Section Trip.
  Variable v : ibcv.
  Hypothesis C : ibctx v.
  Variable RNG : footprint.
  Hypothesis FP : IBFP v RNG.
  Local Abbreviation W := (bc_W v). Local Abbreviation WN := (bc_WN v). Local Abbreviation CP := (bc_CP v).
  Local Abbreviation S := (bc_S v). Local Abbreviation FA := (fa_of (bc_sp v)).

  (** at the trip's head dk_H *)
  Record DKH (b : ibst) (I0 : Z) (R : bvmap 5 word) (M : word -> option byte) : Prop := DKHI {
    dkh_mem : IBMEM v b I0 M;
    dkh_fix : IBFIX v R;
    dkh_cp : getr R 26 = zw AddrA.f_ib_in;
    dkh_vars : IBVARS3S (b_w b) R;
    dkh_left : getr R 19 = zw (ir_left (w_r (b_w b)));
    dkh_put : getr R 12 = zw (W + ir_put (w_r (b_w b)));
    dkh_lenc : cell s6a_segs M (S + 108) 4 (is_length (w_s (b_w b)));
    dkh_offc : cell s6a_segs M (S + 112) 4 (is_offset (w_s (b_w b)));
    dkh_f336 : cell s6a_segs M (FA + 336) 8 ((S + 112) / 2 ^ 3 + 2147450880);
    dkh_s4 : getr R 20 = zw ((S + 108) / 2 ^ 3 + 2147450880);
    dkh_di : DI v b }.

  (** what a trip from dk_H gives when the model goes on (b2 = the trip's state) *)
  Definition dk_post (b b2 : ibst) (M : word -> option byte) (R' : bvmap 5 word) (M' : word -> option byte)
             (pc' : Z) : Prop :=
    ib_mframe v M M' /\ is_length (w_s (b_w b2)) < is_length (w_s (b_w b))
    /\ (is_length (w_s (b_w b2)) <> 0 -> pc' = dk_H /\ exists I2, DKH b2 I2 R' M')
    /\ (is_length (w_s (b_w b2)) = 0 -> pc' = pcb_disp /\ (exists I2, IBMEM v b2 I2 M') /\ IBHEAD v (b_w b2) R'
                                       /\ IBVARS v (b_w b2) R'
                                       /\ cell s6a_segs M' (FA + 392) 8 (ir_left (w_r (b_w b2)))).

  Lemma ibmem_bput_self : forall (b : ibst) (I0 : Z) (M : word -> option byte),
    IBMEM v b I0 M -> IBMEM v (bput b (ir_put (w_r (b_w b)))) I0 M.
  Proof. intros b I0 M HM. rewrite bput_id. exact HM. Qed.

  (** after a path (length - cp stored, IBMEM of dk_w1's state): the byte loop and the trip's end *)
  Lemma dk_rest : forall (b : ibst) (p0 I0 : Z) (R : bvmap 5 word) (M : word -> option byte) (from cp dp dn : Z),
    IBMEM v (bput (bset_w b (dk_w1 (b_w b) cp)) p0) I0 M -> IBFIX v R -> getr R 26 = zw AddrA.f_ib_in ->
    IBVARS3S (b_w b) R -> DI v b ->
    getr R 10 = zw (W + ir_put (w_r (b_w b))) -> getr R 19 = zw (W + ir_put (w_r (b_w b))) ->
    getr R 12 = zw (dp - dn) -> getr R 13 = zw cp -> getr R 14 = zw cp ->
    getr R 20 = zw ((S + 108) / 2 ^ 3 + 2147450880) ->
    cell s6a_segs M (S + 108) 4 (is_length (w_s (b_w b)) - cp) -> cell s6a_segs M (S + 112) 4 (is_offset (w_s (b_w b))) ->
    cell s6a_segs M (FA + 336) 8 ((S + 112) / 2 ^ 3 + 2147450880) ->
    cell s6a_segs M (FA + 392) 8 (ir_left (w_r (b_w b))) ->
    0 <= dp < 2 ^ 31 -> 0 <= dn < 2 ^ 31 -> from = ir_put (w_r (b_w b)) + (dp - dn) ->
    1 <= cp <= ir_left (w_r (b_w b)) -> cp <= is_length (w_s (b_w b)) -> 0 <= from ->
    from + cp <= is_wsize (w_s (b_w b)) ->
    exists R' M' pc', mstepsF s6a_segs RNG (mkst R (zw dk_L) M s6a_rom) (mkst R' (zw pc') M' s6a_rom)
      /\ dk_post b (bset_w b (mct_w (b_w b) from cp)) M R' M' pc'.
  Proof using C FP.
    intros b p0 I0 R M from cp dp dn HM HF H25 HV HD G10 G22 G12 G13 G14 G20 C92 C96 C336 C400 Hdp Hdn Ef Hc Hcl
      Hf Hfw.
    pose proof HD as (HL & D1 & D2 & D3 & D4 & D5 & D6 & D7 & D8 & D9 & D10 & D11 & D12 & D13 & D14).
    pose proof (bx_sp v C) as (Csp1 & Csp2 & Csp3 & Csp4). pose proof (bx_S v C) as (CS1 & CS2 & CS3).
    pose proof (bx_W v C) as (CW1 & CW2 & CW3).
    pose proof (fa_of_bounds (bc_sp v)) as (Fa1 & Fa2). unfold IB_SAVE in *.
    assert (DSF : S + 7176 <= FA \/ FA + 472 <= S).
    { assert (P : forall x, S <= x < S + 7176 -> ~ (FA <= x < FA + (bc_sp v - FA))).
      { intros x Hx. pose proof (proj1 (proj2 (bx_d_sS v C x Hx))) as H. lia. }
      pose proof (ptw_iv S 7176 FA (bc_sp v - FA) ltac:(lia) ltac:(lia) P). lia. }
    assert (DSW : S + 7176 <= W \/ W + WN <= S) by exact (bx_d_SW v C).
    destruct (dk_tail v C RNG FP b p0 I0 R M from cp dp dn HM (IBFIX_L v R HF) HV G10 G22 G12 G13 G14 G20 C400 C92
                Hdp Hdn Ef Hc ltac:(lia) D4 Hf ltac:(lia) ltac:(lia) ltac:(lia) D10 D11)
      as (R1 & M1 & pc1 & MS1 & MF1 & AO1 & HM1 & HF1 & HV1 & R1_22 & R1_12 & FR1 & Pm & Pd).
    destruct (di_mct v b from cp HD Hc Hcl Hf Hfw) as (DI2 & El2).
    assert (Dj : forall a n, (FA <= a /\ a + n <= FA + 392) \/ (FA + 400 <= a /\ a + n <= bc_sp v)
                             \/ (S <= a /\ a + n <= S + 7176) ->
                 disj_franges [(W + ir_put (w_r (b_w b)), cp); (FA + 392, 8)] a n).
    { intros a n H x Hx Hin. cbn [in_franges] in Hin. destruct Hin as [Hin|[Hin|[]]].
      - assert (Hw : W <= x < W + WN) by lia.
        pose proof (proj1 (proj2 (bx_d_sW v C x Hw))) as Hn. lia.
      - lia. }
    assert (C92' : cell s6a_segs M1 (S + 108) 4 (is_length (w_s (b_w b)) - cp))
      by (eapply cell_agree_out; [exact AO1 | apply Dj; right; right; cbn; lia | lia | cbn; lia | exact C92]).
    assert (C96' : cell s6a_segs M1 (S + 112) 4 (is_offset (w_s (b_w b))))
      by (eapply cell_agree_out; [exact AO1 | apply Dj; right; right; cbn; lia | lia | cbn; lia | exact C96]).
    assert (C336' : cell s6a_segs M1 (FA + 336) 8 ((S + 112) / 2 ^ 3 + 2147450880))
      by (eapply cell_agree_out; [exact AO1 | apply Dj; left; cbn; lia | lia | cbn; lia | exact C336]).
    assert (R1_20 : getr R1 20 = zw ((S + 108) / 2 ^ 3 + 2147450880)) by (rewrite FR1 by reflexivity; exact G20).
    assert (HF1' : IBFIX v R1) by (unfold IBFIX; rewrite !FR1 by reflexivity; exact HF).
    assert (R1_25 : getr R1 26 = zw AddrA.f_ib_in) by (rewrite FR1 by reflexivity; exact H25).
    exists R1, M1, pc1. split; [exact MS1|].
    split; [exact MF1|].
    split; [rewrite El2; lia|].
    split.
    - intros NZ. rewrite El2 in NZ. rewrite (Pm NZ). split; [reflexivity|]. exists I0.
      apply DKHI; [exact HM1 | exact HF1' | exact R1_25 | exact HV1 | exact R1_22 | exact R1_12
                  | rewrite El2; exact C92' | exact C96' | exact C336' | exact R1_20 |].
      split; [rewrite El2; lia | exact DI2].
    - intros Z0. rewrite El2 in Z0. destruct (Pd Z0) as (-> & C392'). split; [reflexivity|].
      split; [exists I0; exact HM1|].
      split; [split; [exact HF1' | split; [exact R1_25 | exact R1_22]]|].
      split; [|exact C392'].
      destruct HV1 as (V27 & V18 & V21). unfold IBVARS. cbv zeta. cbn [b_w bset_w].
      split; [exact V27|]. split; [exact V18|]. split; [exact V21 | exact R1_12].
  Qed.

  (** a trip with room left *)
  Lemma dk_trip_left : forall (b : ibst) (I0 : Z) (R : bvmap 5 word) (M : word -> option byte),
    DKH b I0 R M -> 0 < ir_left (w_r (b_w b)) ->
    exists R' M' pc', mstepsF s6a_segs RNG (mkst R (zw dk_H) M s6a_rom) (mkst R' (zw pc') M' s6a_rom)
      /\ dk_post b (bset_w b (match_copy_trip (b_w b))) M R' M' pc'.
  Proof using C FP.
    intros b I0 R M [HM HF H25 HV H22 H11 C92 C96 C336 G20 HD] Hl.
    pose proof HD as (HL & D1 & D2 & D3 & D4 & D5 & D6 & D7 & D8 & D9 & D10 & D11 & D12 & D13 & D14).
    pose proof (bx_sp v C) as (Csp1 & Csp2 & Csp3 & Csp4). pose proof (bx_S v C) as (CS1 & CS2 & CS3).
    pose proof (bx_W v C) as (CW1 & CW2 & CW3).
    pose proof (bx_am v C) as (Am_C & Am_F & Am_N & Am_Z & Am_S & Am_P & Am_W & _).
    pose proof (fa_of_bounds (bc_sp v)) as (Fa1 & Fa2). unfold IB_SAVE in *.
    assert (W47 : W + WN <= 2 ^ 47) by (clear - Am_W CW1; unfold amem_rng, SHB, HIGHMEM_LO in Am_W; lia).
    assert (S47 : S + 7176 <= 2 ^ 47) by (clear - Am_S; unfold amem_rng, SHB, HIGHMEM_LO in Am_S; lia).
    assert (AmF : amem_rng FA 472) by (clear - Am_F Fa1 Fa2; unfold amem_rng in *; lia).
    assert (DSF : S + 7176 <= FA \/ FA + 472 <= S).
    { assert (P : forall x, S <= x < S + 7176 -> ~ (FA <= x < FA + (bc_sp v - FA))).
      { intros x Hx. pose proof (proj1 (proj2 (bx_d_sS v C x Hx))) as H. lia. }
      pose proof (ptw_iv S 7176 FA (bc_sp v - FA) ltac:(lia) ltac:(lia) P). lia. }
    pose proof HF as (F2 & F8 & F9 & F23 & F24 & F3 & F4 & F20).
    assert (Ho : is_offset (w_s (b_w b)) <= is_wsize (w_s (b_w b))) by (destruct (_ <? _); lia).
    pose proof (bm_wsize _ _ _ _ HM) as Cws.
    (* frame 400 := left *)
    destruct (dk_go RNG M R FA (W + ir_put (w_r (b_w b))) (ir_left (w_r (b_w b))) F9 H11 H22 ltac:(lia) ltac:(lia)
                ltac:(lia) ltac:(intros x Hx; apply (bm_map_f _ _ _ _ HM); lia) (fp_frame472 v RNG FP C))
      as (R1 & MS1 & R1_22 & R1_10 & FR1).
    pose proof (ibmem_f400 v b I0 M (ir_left (w_r (b_w b))) C HM) as HM1.
    set (M1 := wbytes M (zw (FA + 392)) (Z_to_le_bytes 8 (ir_left (w_r (b_w b))))) in *.
    assert (Cw1 : forall a n vv, cell s6a_segs M a n vv -> 0 <= a -> a + Z.of_nat n <= 2 ^ 64 ->
                  (a + Z.of_nat n <= FA + 392 \/ FA + 400 <= a) -> cell s6a_segs M1 a n vv).
    { intros a n vv Hc H1 H2 H3. subst M1. apply cell_write_other; [exact Hc | ..]; rewrite ?length_Z_to_le_bytes; lia. }
    assert (C400 : cell s6a_segs M1 (FA + 392) 8 (ir_left (w_r (b_w b)))) by (subst M1; apply cell_write_same; lia).
    assert (MF1 : ib_mframe v M M1) by (subst M1; mfr 0).
    pose proof (bm_fr _ _ _ _ HM1) as Hfr1. pose proof (bm_sh _ _ _ _ HM1) as (_ & _ & ZS1 & _).
    assert (C96a : cell s6a_segs M1 (S + 112) 4 (is_offset (w_s (b_w b)))) by (apply Cw1; [exact C96 | lia | cbn; lia | cbn; lia]).
    assert (C92a : cell s6a_segs M1 (S + 108) 4 (is_length (w_s (b_w b)))) by (apply Cw1; [exact C92 | lia | cbn; lia | cbn; lia]).
    assert (Cwsa : cell s6a_segs M1 (S + 72) 4 (is_wsize (w_s (b_w b)))) by (apply Cw1; [exact Cws | lia | cbn; lia | cbn; lia]).
    assert (C336a : cell s6a_segs M1 (FA + 336) 8 ((S + 112) / 2 ^ 3 + 2147450880))
      by (apply Cw1; [exact C336 | lia | cbn; lia | cbn; lia]).
    assert (G20a : getr R1 20 = zw ((S + 108) / 2 ^ 3 + 2147450880)) by (rewrite FR1 by reflexivity; exact G20).
    assert (W92 : forall x : word, S + 108 <= bv_unsigned x < S + 112 -> M1 x <> None)
      by (intros x Hx; subst M1; apply wbytes_grows, (bm_map_S _ _ _ _ HM); lia).
    assert (HF1 : IBFIX v R1) by (unfold IBFIX; rewrite !FR1 by reflexivity; exact HF).
    assert (R1_25 : getr R1 26 = zw AddrA.f_ib_in) by (rewrite FR1 by reflexivity; exact H25).
    assert (HV1 : IBVARS3S (b_w b) R1) by (unfold IBVARS3S; rewrite !FR1 by reflexivity; exact HV).
    pose proof HF1 as (F2' & F8' & F9' & F23' & F24' & F3' & F4' & F20').
    destruct (mct_cases v b HD Hl) as [(A & EA) | (B & EB)].
    - (* path A: from = put + (wsize - offset) *)
      rewrite EA.
      set (cp := Z.min (ir_left (w_r (b_w b)) - (is_wsize (w_s (b_w b)) - is_offset (w_s (b_w b))))
                       (is_length (w_s (b_w b)))) in *.
      assert (Hcp : 1 <= cp <= ir_left (w_r (b_w b)) - (is_wsize (w_s (b_w b)) - is_offset (w_s (b_w b)))
                    /\ cp <= is_length (w_s (b_w b))) by (subst cp; lia).
      destruct (dk_pathA M1 R1 FA S (W + ir_put (w_r (b_w b))) (is_wsize (w_s (b_w b))) (is_offset (w_s (b_w b)))
                  (is_length (w_s (b_w b))) (ir_left (w_r (b_w b))) RNG
                  F9' R1_22 G20a ltac:(lia) ltac:(lia) CS3 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)
                  DSF Am_S AmF ZS1 ltac:(fsl Hfr1) C336a ltac:(fsl Hfr1) ltac:(fsl Hfr1) ltac:(fsl Hfr1) C400
                  Cwsa C96a C92a W92 (fp_frame472 v RNG FP C) (fp_S v RNG FP) (fp_shS v RNG FP C) A)
        as (R2 & MS2 & R2_10 & R2_12 & R2_13 & R2_14 & FR2).
      fold cp in MS2, R2_13, R2_14.
      pose proof (ibmem_lenst v C b (dk_w1 (b_w b) cp) I0 M1 (is_length (w_s (b_w b)) - cp) HM1
                    eq_refl eq_refl eq_refl eq_refl eq_refl) as HM2.
      set (M2 := wbytes M1 (zw (S + 108)) (Z_to_le_bytes 4 (is_length (w_s (b_w b)) - cp))) in *.
      assert (Cw2 : forall a n vv, cell s6a_segs M1 a n vv -> 0 <= a -> a + Z.of_nat n <= 2 ^ 64 ->
                    (a + Z.of_nat n <= S + 108 \/ S + 112 <= a) -> cell s6a_segs M2 a n vv).
      { intros a n vv Hc' H1 H2 H3. subst M2. apply cell_write_other; [exact Hc' | ..]; rewrite ?length_Z_to_le_bytes; lia. }
      assert (MF2 : ib_mframe v M1 M2) by (subst M2; mfr 3).
      destruct (dk_rest b _ I0 R2 M2
                  (ir_put (w_r (b_w b)) + (is_wsize (w_s (b_w b)) - is_offset (w_s (b_w b)))) cp
                  (is_wsize (w_s (b_w b)) - is_offset (w_s (b_w b))) 0
                  (ibmem_bput_self _ I0 M2 HM2)
                  ltac:(unfold IBFIX; rewrite !FR2 by reflexivity; exact HF1)
                  ltac:(rewrite FR2 by reflexivity; exact R1_25)
                  ltac:(unfold IBVARS3S; rewrite !FR2 by reflexivity; exact HV1)
                  HD R2_10 ltac:(rewrite FR2 by reflexivity; exact R1_22)
                  ltac:(rewrite Z.sub_0_r; exact R2_12) R2_13 R2_14
                  ltac:(rewrite FR2 by reflexivity; exact G20a)
                  ltac:(subst M2; apply cell_write_same; lia)
                  ltac:(apply Cw2; [exact C96a | lia | cbn; lia | cbn; lia])
                  ltac:(apply Cw2; [exact C336a | lia | cbn; lia | cbn; lia])
                  ltac:(apply Cw2; [exact C400 | lia | cbn; lia | cbn; lia])
                  ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia))
        as (R3 & M3 & pc3 & MS3 & MF3 & Post).
      exists R3, M3, pc3.
      split; [exact (mstepsF_trans s6a_segs RNG _ _ _ MS1 (mstepsF_trans s6a_segs RNG _ _ _ MS2 MS3))|].
      split; [exact (ib_mframe_trans v _ _ _ MF1 (ib_mframe_trans v _ _ _ MF2 MF3)) | exact Post].
    - (* path B: from = put - offset *)
      rewrite EB.
      set (cp := Z.min (ir_left (w_r (b_w b))) (is_length (w_s (b_w b)))) in *.
      assert (Hcp : 1 <= cp <= ir_left (w_r (b_w b)) /\ cp <= is_length (w_s (b_w b))) by (subst cp; lia).
      destruct (dk_pathB M1 R1 FA S (W + ir_put (w_r (b_w b))) (is_wsize (w_s (b_w b))) (is_offset (w_s (b_w b)))
                  (is_length (w_s (b_w b))) (ir_left (w_r (b_w b))) RNG
                  F9' R1_22 G20a ltac:(lia) ltac:(lia) CS3 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)
                  DSF Am_S AmF ZS1 ltac:(fsl Hfr1) C336a ltac:(fsl Hfr1) ltac:(fsl Hfr1) ltac:(fsl Hfr1) C400
                  Cwsa C96a C92a W92 (fp_frame472 v RNG FP C) (fp_S v RNG FP) (fp_shS v RNG FP C) B)
        as (R2 & MS2 & R2_10 & R2_12 & R2_13 & R2_14 & FR2).
      fold cp in MS2, R2_13, R2_14.
      pose proof (ibmem_lenst v C b (dk_w1 (b_w b) cp) I0 M1 (is_length (w_s (b_w b)) - cp) HM1
                    eq_refl eq_refl eq_refl eq_refl eq_refl) as HM2.
      set (M2 := wbytes M1 (zw (S + 108)) (Z_to_le_bytes 4 (is_length (w_s (b_w b)) - cp))) in *.
      assert (Cw2 : forall a n vv, cell s6a_segs M1 a n vv -> 0 <= a -> a + Z.of_nat n <= 2 ^ 64 ->
                    (a + Z.of_nat n <= S + 108 \/ S + 112 <= a) -> cell s6a_segs M2 a n vv).
      { intros a n vv Hc' H1 H2 H3. subst M2. apply cell_write_other; [exact Hc' | ..]; rewrite ?length_Z_to_le_bytes; lia. }
      assert (MF2 : ib_mframe v M1 M2) by (subst M2; mfr 3).
      destruct (dk_rest b _ I0 R2 M2 (ir_put (w_r (b_w b)) - is_offset (w_s (b_w b))) cp 0 (is_offset (w_s (b_w b)))
                  (ibmem_bput_self _ I0 M2 HM2)
                  ltac:(unfold IBFIX; rewrite !FR2 by reflexivity; exact HF1)
                  ltac:(rewrite FR2 by reflexivity; exact R1_25)
                  ltac:(unfold IBVARS3S; rewrite !FR2 by reflexivity; exact HV1)
                  HD R2_10 ltac:(rewrite FR2 by reflexivity; exact R1_22)
                  ltac:(rewrite Z.sub_0_l; exact R2_12) R2_13 R2_14
                  ltac:(rewrite FR2 by reflexivity; exact G20a)
                  ltac:(subst M2; apply cell_write_same; lia)
                  ltac:(apply Cw2; [exact C96a | lia | cbn; lia | cbn; lia])
                  ltac:(apply Cw2; [exact C336a | lia | cbn; lia | cbn; lia])
                  ltac:(apply Cw2; [exact C400 | lia | cbn; lia | cbn; lia])
                  ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia))
        as (R3 & M3 & pc3 & MS3 & MF3 & Post).
      exists R3, M3, pc3.
      split; [exact (mstepsF_trans s6a_segs RNG _ _ _ MS1 (mstepsF_trans s6a_segs RNG _ _ _ MS2 MS3))|].
      split; [exact (ib_mframe_trans v _ _ _ MF1 (ib_mframe_trans v _ _ _ MF2 MF3)) | exact Post].
  Qed.
End Trip.
End FXG.
