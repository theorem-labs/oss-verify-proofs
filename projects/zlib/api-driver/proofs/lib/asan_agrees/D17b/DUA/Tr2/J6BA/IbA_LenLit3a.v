(* ZIB_A, arm group LEN (g-residue,           ): LEN's len_k for a literal with no room left, over the walk's relation
   on the dsl ASan image (the twin of                  ): from the symbol's end ls_E, ROOM's flush (IbA_LenLit1c.ll_flush:
   whave := wsize) and out(out_desc, window, wsize) (IbCb6a.ib_out_run, IbOut6a.ibmem_room); out() says stop: frame
   400 := wsize, inf_leave with Z_BUF_ERROR (ll_or_stop); else put := window and the literal's store
   (ll_or_go, IbA_LenLit1b.ll_store, IbA_LenLit2a.ibmem_lit).
   zlib 1.4 (unit-d           ): the entry is IbA_LenSym7a's lsE_post (IBFIXL / IBVARS3S, s3 = left = 0, s4 =
   &length's shadow byte, put in frame 296); out() runs with s3 = wsize, s6 = window, s10 = strm (callee-saved).
   On stop the leave spills s3 = wsize to frame 392; on go the store ll_store runs with a3 = window, s3 = wsize, and
   the head spills left - 1 to frame 392. IbA_LenLit2a.ibmem_lit takes IBMEM of the state itself: the room state's
   bput form moves to it by IbA_LenLit2a.ibmem_rw. *)
(*                      (A08 speed helper,                                     ):      SPEED EDITION of         's published
   6cdcbfbe350047468771ebce06562648. Proof only; no statement changes. In the go branch: (1) `unfold hd2 in DSF, DWF, DSW`
   moves after the frame split (the three disjunctions were in scope of mfc's lia); (2) mfc is opened, one step per
   sentence; its intros are named (x N1..N8) and each of its ten side goals tries `clear - N1 .. N8 Fa1 CW3; lia` before
   lia_k (lia_k's keep_arithD drops the negated conjunctions N1 .. N8). The old sentence took 53.1 s. (3) out()'s
   `destruct (ib_out_run ..)` (2.17 s at load 98) is the same application with its arguments given over several sentences
   (pose proof, then specialize, in order), then destruct; ROOM's `destruct (ll_flush ..)` the same way. *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require ShadowSym.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.J6S Require Import InflMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require ZArmsGen.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6BP Require Import IbA_LenSym0p. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6BP Require IbA_LenLit3p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbCtx6a IbLib6a IbRt6a IbMem6a IbIn6a IbCb6a IbPull6a IbOut6a IbFp6a IbA_Sto6a IbA_DistPre IbA_LenSym2a IbA_LenLit1b IbA_LenLit1c IbA_LenLit2a.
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

Local Ltac keepr :=
  repeat match goal with
  | H : forall q, @?P q -> getr ?R' q = getr ?R q |- context [getr ?R' ?r] => rewrite (H r) by reflexivity
  end.
Local Ltac fsl Hfr :=
  apply (ib_fslot _ _); [exact Hfr | unfold ib_fslots; cbn [In]; repeat (first [left; reflexivity | right])].
Local Ltac mfc :=
  split; [intros ? ?; repeat apply wbytes_grows; assumption|];
  intros ? ? ? ? ? ? ? ? ?; rewrite !wbytes_inside; rewrite ?length_Z_to_le_bytes;
  first [reflexivity | cbn [Z.of_nat Pos.of_succ_nat Pos.succ]; lia].
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.
Section Flush.
  Variable v : ibcv.
  Hypothesis C : ibctx v.
  Variable RNG : footprint.
  Hypothesis FP : IBFP v RNG.
  Local Abbreviation S := (bc_S v). Local Abbreviation FA := (fa_of (bc_sp v)). Local Abbreviation CP := (bc_CP v).
  Local Abbreviation W := (bc_W v). Local Abbreviation WN := (bc_WN v). Local Abbreviation CSP := (bc_CSP v).

  Lemma ll_arm_lit_flushA : forall (b : ibst) (I0 : Z) (R : bvmap 5 word) (M : word -> option byte) (here : Z),
    IBMEM v b I0 M -> IBFIXL v R -> IBVARS3S (b_w b) R -> getr R 10 = zw (code_op here) ->
    getr R 19 = zw (ir_left (w_r (b_w b))) -> getr R 20 = zw ((S + 108) / 2 ^ 3 + 2147450880) ->
    cell s6a_segs M (S + 108) 4 (code_val here) -> cell s6a_segs M (FA + 296) 8 (W + ir_put (w_r (b_w b))) ->
    is_mode (w_s (b_w b)) = LEN -> is_length (w_s (b_w b)) = code_val here -> code_op here = 0 -> code_val here < 256 ->
    ir_left (w_r (b_w b)) = 0 -> 0 <= ir_put (w_r (b_w b)) -> 0 < is_wsize (w_s (b_w b)) < 2 ^ 31 ->
    ir_put (w_r (b_w b)) <= WN -> is_wsize (w_s (b_w b)) <= WN ->
    is_wsize (w_s (b_w b)) <= arr_len (is_window (w_s (b_w b))) ->
    (forall j, 0 <= j < is_wsize (w_s (b_w b)) -> 0 <= arr_get (is_window (w_s (b_w b))) j < 256) ->
    0 <= ZArmsGen.ibo_total (b_o b) <= DslZlib.IB_OUT_MAX -> 0 <= ZArmsGen.ibo_calls (b_o b) < 2 ^ 62 ->
    0 <= ZArmsGen.ibo_h (b_o b) < 2 ^ 64 ->
    exists R' M' pc', mstepsF s6a_segs RNG (mkst R (zw ls_E) M s6a_rom) (mkst R' (zw pc') M' s6a_rom)
      /\ ib_arm_post v (match len_k here b with BOk _ _ b2 => BOk bool true b2 | BOut _ b2 => BOut bool b2 end)
                     M R' M' pc'.
  Proof using C FP.
    intros b I0 R M here HM HF HV G10 G19 G20 C92 C296 Hm Hlen Hop Hval L0 Hp Hws HpN HwN Hwl Hwb Hto Hca Hhh.
    pose proof (bx_sp v C) as (Csp1 & Csp2 & Csp3 & Csp4). pose proof (bx_S v C) as (CS1 & CS2 & CS3).
    pose proof (bx_CP v C) as (CC1 & CC2 & CC3). pose proof (bx_NF v C) as (CNF1 & CNF2 & CNF3).
    pose proof (bx_CSP v C) as (CC'1 & CC'2 & CC'3). pose proof (bx_W v C) as (CW1 & CW2 & CW3).
    pose proof (bx_am v C) as (Am_C & Am_F & Am_N & Am_Z & Am_S & Am_P & Am_W & _).
    pose proof (fa_of_bounds (bc_sp v)) as (Fa1 & Fa2). unfold IB_SAVE, IB_NFR in *.
    pose proof (bx_W8 v C) as W8. pose proof (bx_o_S v C) as OS.
    assert (CST : IB_CSTK = 16384) by reflexivity.
    assert (S47 : S + 7176 <= 2 ^ 47) by (clear - Am_S; unfold amem_rng, SHB, HIGHMEM_LO in Am_S; lia).
    assert (P47 : CP + 48 <= 2 ^ 47) by (clear - Am_P CC1; unfold amem_rng, SHB, HIGHMEM_LO in Am_P; lia).
    assert (W47 : W + WN <= 2 ^ 47) by (clear - Am_W CW1; unfold amem_rng, SHB, HIGHMEM_LO in Am_W; lia).
    assert (AmF : amem_rng FA 472) by (clear - Am_F Fa1 Fa2; unfold amem_rng in *; lia).
    pose proof (bx_ZP v C) as (CZ1 & CZ2 & CZ3).
    assert (Z47 : bc_ZP v + 112 <= 2 ^ 47) by (clear - Am_Z; unfold amem_rng, SHB, HIGHMEM_LO in Am_Z; lia).
    assert (DSC : hd2 (S + 7176 <= CP \/ CP + 48 <= S)) by exact (bx_d_SC v C).
    assert (DCW : hd2 (CP + 48 <= W \/ W + WN <= CP)) by exact (bx_d_CW v C).
    assert (DSW : hd2 (S + 7176 <= W \/ W + WN <= S)) by exact (bx_d_SW v C).
    assert (DSF : hd2 (S + 7176 <= FA \/ FA + 472 <= S)).
    { unfold hd2. assert (P : forall x, S <= x < S + 7176 -> ~ (FA <= x < FA + (bc_sp v - FA))).
      { intros x Hx. pose proof (proj1 (proj2 (bx_d_sS v C x Hx))) as H. lia. }
      pose proof (ptw_iv S 7176 FA (bc_sp v - FA) ltac:(lia) ltac:(lia) P). lia. }
    assert (DCF : hd2 (CP + 48 <= FA \/ FA + 472 <= CP)).
    { unfold hd2. assert (P : forall x, CP <= x < CP + 48 -> ~ (FA <= x < FA + (bc_sp v - FA))).
      { intros x Hx. pose proof (proj1 (proj2 (bx_d_sC v C x Hx))) as H. lia. }
      pose proof (ptw_iv CP 48 FA (bc_sp v - FA) ltac:(lia) ltac:(lia) P). lia. }
    assert (DWF : hd2 (W + WN <= FA \/ FA + 472 <= W)).
    { unfold hd2. assert (P : forall x, W <= x < W + WN -> ~ (FA <= x < FA + (bc_sp v - FA))).
      { intros x Hx. pose proof (proj1 (proj2 (bx_d_sW v C x Hx))) as H. lia. }
      pose proof (ptw_iv W WN FA (bc_sp v - FA) ltac:(lia) ltac:(lia) P). lia. }
    assert (DCs : hd2 (CSP <= CP \/ CP + 48 <= CSP - 8)).
    { unfold hd2. assert (P : forall x, CP <= x < CP + 48 -> ~ (CSP - 16384 <= x < CSP - 16384 + 16384)).
      { intros x Hx. pose proof (proj1 (bx_d_sC v C x Hx)) as H. lia. }
      pose proof (ptw_iv CP 48 (CSP - 16384) 16384 ltac:(lia) ltac:(lia) P). lia. }
    assert (DWs : hd2 (CSP <= W \/ W + WN <= CSP - 8)).
    { unfold hd2. assert (P : forall x, W <= x < W + WN -> ~ (CSP - 16384 <= x < CSP - 16384 + 16384)).
      { intros x Hx. pose proof (proj1 (bx_d_sW v C x Hx)) as H. lia. }
      pose proof (ptw_iv W WN (CSP - 16384) 16384 ltac:(lia) ltac:(lia) P). lia. }
    pose proof HF as (F2 & F8 & F9 & F23 & F25 & F3 & F4).
    pose proof (bm_fr _ _ _ _ HM) as Hfr.
    set (ws := is_wsize (w_s (b_w b))) in *.
    pose proof (bm_sh _ _ _ _ HM) as (G1s & G2s & ZS & ZZ & Zc & Zw & _ & _ & _ & _ & _ & _ & Stk).
    pose proof (bm_wsize _ _ _ _ HM) as Cws. pose proof (bm_window _ _ _ _ HM) as CW.
    pose proof (bm_win _ _ _ _ HM) as Swin.
    pose proof (code_val_range here) as Rv.
    assert (HM0 : IBMEM v (bput b (ir_put (w_r (b_w b)))) I0 M) by (rewrite bput_id; exact HM).
    rewrite Hop in G10. rewrite L0 in G19.
    (* ROOM's flush to out()'s entry *)
    (* (speed edition) the same application of ll_flush, its arguments given over several sentences, in order *)
    pose proof (ll_flush RNG M R FA S (bc_ZP v) (W + ir_put (w_r (b_w b))) W ws CP F9 G10 G19 ltac:(lia) ltac:(lia) CS3
                ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) DSF Am_S AmF ZS) as HFL.
    specialize (HFL ltac:(fsl Hfr) C296 ltac:(fsl Hfr) ltac:(fsl Hfr) ltac:(fsl Hfr) ltac:(fsl Hfr) ltac:(fsl Hfr)).
    specialize (HFL ltac:(fsl Hfr) ltac:(fsl Hfr) ltac:(fsl Hfr) ltac:(fsl Hfr) CW Cws
                ltac:(intros x Hx; apply (bm_map_S _ _ _ _ HM); lia)
                (fp_frame472 v RNG FP C) (fp_S v RNG FP) (fp_shS v RNG FP C)).
    destruct HFL as (R1 & MS1 & R1_10 & R1_11 & R1_12 & R1_1 & R1_19 & R1_22 & R1_26 & FR1).
    set (Mpre := wbytes M (zw (S + 76)) (Z_to_le_bytes 4 ws)) in *.
    assert (CwX : forall a n vv, cell s6a_segs M a n vv -> 0 <= a -> a + Z.of_nat n <= 2 ^ 64 ->
                  (a + Z.of_nat n <= S + 76 \/ S + 80 <= a) -> cell s6a_segs Mpre a n vv).
    { intros a n vv Hc H1 H2 H3. subst Mpre. apply cell_write_other; [exact Hc | ..]; rewrite ?length_Z_to_le_bytes; lia. }
    assert (A1 : agree_out [(S + 76, 4)] M Mpre).
    { intros x Hx. cbn [in_franges] in Hx. subst Mpre.
      rewrite (wbytes_inside _ (S + 76)); rewrite ?length_Z_to_le_bytes; try reflexivity; lia. }
    destruct (bm_ctx _ _ _ _ HM) as (Cinp & Cinn & Csrv & Ctot & Ccal & Cstp & Chh).
    assert (Zw0 : shz0 s6a_segs M W WN) by (apply shz_shz0; [lia | lia | exact W8 | exact Zw]).
    assert (ShS : forall y, shadow_of W <= y < shadow_of W + Z.of_nat (nshz W WN) -> ~ (S + 76 <= y < S + 80)).
    { intros y Hy Hin. apply (no_shadow_in S 7176 W WN y Am_S Am_W ltac:(lia) ltac:(lia) Hy). }
    assert (ShC : forall y, shadow_of CP <= y < shadow_of CP + Z.of_nat (nshz CP 48) -> ~ (S + 76 <= y < S + 80)).
    { intros y Hy Hin. apply (no_shadow_in S 7176 CP 48 y Am_S Am_P ltac:(lia) ltac:(lia) Hy). }
    (* the shadow ranges out()'s run checks, apart from its writes *)
    assert (Sc : forall y, shadow_of CP <= y < shadow_of CP + Z.of_nat (nshz CP 48) ->
                  ~ (CSP - 16384 <= y < CSP - 16384 + 16384) /\ ~ (CP <= y < CP + 48)).
    { intros y Hy. split.
      - intros Hin. apply (ShadowSym.shadow_rng_apart (CSP - 16384) 16384 CP 48 Am_C Am_P ltac:(lia) y Hy). left. exact Hin.
      - intros Hin. apply (ShadowSym.shadow_rng_apart CP 48 CP 48 Am_P Am_P ltac:(lia) y Hy). left. exact Hin. }
    assert (Swp' : forall y, shadow_of W <= y < shadow_of W + Z.of_nat (nshz W WN) ->
                  ~ (CSP - 16384 <= y < CSP - 16384 + 16384) /\ ~ (CP <= y < CP + 48)).
    { intros y Hy. split.
      - intros Hin. apply (ShadowSym.shadow_rng_apart (CSP - 16384) 16384 W WN Am_C Am_W ltac:(lia) y Hy). left. exact Hin.
      - intros Hin. apply (ShadowSym.shadow_rng_apart CP 48 W WN Am_P Am_W ltac:(lia) y Hy). left. exact Hin. }
    pose proof (nshz_pos CP 48 ltac:(lia) ltac:(lia)) as NC. pose proof (nshz_pos W WN ltac:(lia) ltac:(lia)) as NW.
    assert (D4' : hd2 (shadow_of CP + Z.of_nat (nshz CP 48) <= CSP - 8 \/ CSP <= shadow_of CP)). unfold hd2.
    { pose proof (ptw_iv (shadow_of CP) (Z.of_nat (nshz CP 48)) (CSP - 16384) 16384 ltac:(lia) ltac:(lia)
                    (fun y Hy => proj1 (Sc y Hy))). lia. }
    assert (D5' : hd2 (shadow_of CP + Z.of_nat (nshz CP 48) <= CP \/ CP + 48 <= shadow_of CP)). unfold hd2.
    { pose proof (ptw_iv (shadow_of CP) (Z.of_nat (nshz CP 48)) CP 48 ltac:(lia) ltac:(lia)
                    (fun y Hy => proj2 (Sc y Hy))). lia. }
    assert (D6' : hd2 (shadow_of W + Z.of_nat (nshz W WN) <= CSP - 8 \/ CSP <= shadow_of W)). unfold hd2.
    { pose proof (ptw_iv (shadow_of W) (Z.of_nat (nshz W WN)) (CSP - 16384) 16384 ltac:(lia) ltac:(lia)
                    (fun y Hy => proj1 (Swp' y Hy))). lia. }
    assert (D7' : hd2 (shadow_of W + Z.of_nat (nshz W WN) <= CP \/ CP + 48 <= shadow_of W)). unfold hd2.
    { pose proof (ptw_iv (shadow_of W) (Z.of_nat (nshz W WN)) CP 48 ltac:(lia) ltac:(lia)
                    (fun y Hy => proj2 (Swp' y Hy))). lia. }
    (* out(out_desc, window, wsize) *)
    (* (speed edition) the same application of ib_out_run, its arguments given over several sentences, in order *)
    pose proof (ib_out_run RNG Mpre R1 CSP CP W ws W WN (is_window (w_s (b_w b))) (b_o b) (zw ll_OR)
                R1_10 R1_11 R1_12 R1_1 ll_OR_ret ltac:(keepr; exact F2) ltac:(lia) CC3 ltac:(lia) ltac:(lia) ltac:(lia)
                ltac:(lia) ltac:(lia) CC'3 Hto Hca Hhh Hwb) as HOR.
    specialize (HOR ltac:(apply CwX; [exact Ctot | lia | lia | unfold hd2 in DSC; lia])
                ltac:(apply CwX; [exact Ccal | lia | lia | unfold hd2 in DSC; lia])
                ltac:(apply CwX; [exact Cstp | lia | lia | unfold hd2 in DSC; lia])
                ltac:(apply CwX; [exact Chh | lia | lia | unfold hd2 in DSC; lia])).
    specialize (HOR ltac:(intros j Hj; apply CwX; [apply Swin; lia | lia | lia | unfold hd2 in DSW; lia])
                ltac:(apply CwX; [exact G1s | unfold A_SHGOT; lia | unfold A_SHGOT; lia | unfold A_SHGOT; lia])
                ltac:(apply CwX; [exact G2s | unfold A_SHVAR; lia | unfold A_SHVAR; lia | unfold A_SHVAR; lia])).
    specialize (HOR ltac:(eapply shz0_agree; [exact A1 | intros y Hy Hin; cbn [in_franges] in Hin;
                                          destruct Hin as [Hin|[]]; exact (ShC y Hy ltac:(lia)) | exact Zc])
                ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)).
    specialize (HOR ltac:(eapply shz0_agree; [exact A1 | intros y Hy Hin; cbn [in_franges] in Hin;
                                          destruct Hin as [Hin|[]]; exact (ShS y Hy ltac:(lia)) | exact Zw0])
                DCs ltac:(unfold hd2 in DWs; lia) ltac:(unfold hd2 in DCW; lia) D4' D5' D6' D7').
    specialize (HOR ltac:(intros x Hx; subst Mpre; apply wbytes_grows, (bm_map_cs _ _ _ _ HM); lia)
                ltac:(intros x Hx; subst Mpre; apply wbytes_grows, (bm_map_C _ _ _ _ HM); lia)
                (fp_cstk16 v RNG FP C) (fp_CP v RNG FP) (fp_img v RNG FP) (fp_shCP v RNG FP C)
                (fp_W v RNG FP) (fp_shW v RNG FP)).
    destruct HOR as (R2 & M2 & MS2 & R2_10 & R2_2 & FR2 & Ct2 & Cc2 & Cs2 & Ch2 & G2 & E2).
    cbv zeta in R2_10, Ct2, Cc2, Cs2, Ch2.
    set (o' := fst (ZArmsGen.ib_out (b_o b) (arr_slice (is_window (w_s (b_w b))) 0 ws))) in *.
    pose proof (ibmem_room v C b (ir_put (w_r (b_w b))) I0 M M2 o' HM0 ltac:(lia) G2 E2 Ct2 Cc2 Cs2 Ch2) as HM2.
    assert (MF2 : ib_mframe v M M2).
    { split; [intros x Hx; apply G2; subst Mpre; apply wbytes_grows, Hx|].
      intros x X1 X2 X3 X4 X5 X6 X7 X8.
      rewrite E2 by (intros H; first [apply X3; unfold IB_CSTK in *; lia | apply X7; left; lia | apply X7; right; exact H]).
      apply A1. cbn [in_franges]. lia. }
    assert (A2 : agree_out [(S + 76, 4); (CSP - 8, 8); (CP + 16, 20); (CP + 40, 8)] M M2).
    { intros x Hx. cbn [in_franges] in Hx. rewrite E2 by lia. apply A1. cbn [in_franges]. lia. }
    assert (C2 : forall a n vv, cell s6a_segs M a n vv -> 0 <= a -> a + Z.of_nat n <= 2 ^ 64 ->
                 S <= a -> a + Z.of_nat n <= S + 7176 -> (a + Z.of_nat n <= S + 76 \/ S + 80 <= a) ->
                 cell s6a_segs M2 a n vv).
    { intros a n vv Hc H1 H2 H3 H4 H5. eapply cell_agree_out; [exact A2 | | lia | lia | exact Hc].
      intros x Hx Hin. cbn [in_franges] in Hin. unfold hd2 in DSC.
      pose proof (proj1 (bx_d_sS v C x ltac:(lia))) as N. unfold IB_CSTK in N. lia. }
    rewrite (IbA_LenLit3p.len_k_lit_flush b here Hop L0). cbv zeta. fold ws. fold o'. rewrite Hlen.
    destruct (snd (ZArmsGen.ib_out (b_o b) (arr_slice (is_window (w_s (b_w b))) 0 ws))) eqn:Est;
      try rewrite Est in R2_10; cbv beta iota.
    - (* out() said stop: frame 392 := wsize, inf_leave *)
      destruct (ll_or_stop RNG M2 R2 FA (bc_ZP v) ws 1 R2_10 ltac:(lia) ltac:(lia) ltac:(keepr; exact F9)
                  ltac:(keepr; exact R1_19) ltac:(keepr; exact R1_26)
                  ltac:(lia) ltac:(lia) ltac:(lia)
                  ltac:(intros x Hx; apply G2; subst Mpre; apply wbytes_grows, (bm_map_f _ _ _ _ HM); lia)
                  (fp_frame472 v RNG FP C))
        as (R3 & MS3 & R3_19 & R3_24 & R3_22 & FR3).
      exists R3, (wbytes M2 (zw (FA + 392)) (Z_to_le_bytes 8 ws)), pcb_leave.
      split; [exact (mstepsF_trans s6a_segs RNG _ _ _ MS1 (mstepsF_trans s6a_segs RNG _ _ _ MS2 MS3))|].
      unfold ib_arm_post.
      split.
      { apply (ib_mframe_trans v M M2); [exact MF2|].
        apply ib_mframe_w; rewrite ?length_Z_to_le_bytes; [lia | lia | intros ? ?; left; lia]. }
      split; [reflexivity|].
      split; [exists I0, (ir_put (w_r (b_w b))); exact (ibmem_ret v _ _ _ I0 _ Z_BUF_ERROR (ibmem_f400 v _ I0 M2 ws C HM2))|].
      (* "IBFIX set": out()'s refusal path reloads s6 = strm (ll_or_stop's R3_22) *)
      split; [unfold IBFIX; keepr; rewrite R2_2; keepr;
              pose proof HF as (_ & F8l & F9l & F23l & F25l & F3l & F4l);
              repeat split; first [reflexivity | assumption]|].
      split.
      { unfold IBVARSL, room_w. cbn [b_w set_ret w_r wset_r irset_ret irset_left irset_put ir_have].
        keepr. exact (proj2 (proj2 HV)). }
      cbn [b_w set_ret room_w w_r wset_r irset_ret irset_left irset_put ir_left ir_ret].
      split; [apply cell_write_same; lia|].
      split; [exact R3_19 | exact R3_24].
    - (* out() went on: put := window, the literal's store at the window's start *)
      destruct (ll_or_go RNG M2 R2 FA (bc_ZP v) W R2_10 ltac:(keepr; exact R1_22) ltac:(keepr; exact R1_26)
                  ltac:(keepr; exact F9) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(fsl (bm_fr _ _ _ _ HM2))
                  (fp_frame472 v RNG FP C))
        as (R3 & MS3 & R3_13 & R3_22 & R3_26 & FR3).
      pose proof (bm_fr _ _ _ _ HM2) as Hfr2. pose proof (bm_sh _ _ _ _ HM2) as (_ & _ & ZS2 & _ & _ & ZW2 & _).
      destruct (ll_store M2 R3 FA S W WN W ws (code_val here) RNG
                  ltac:(keepr; exact F9) R3_13 ltac:(keepr; exact R1_19) ltac:(keepr; exact G20) ltac:(keepr; exact F25)
                  ltac:(lia) ltac:(lia) CS3 ltac:(lia) ltac:(lia) W47 ltac:(lia) ltac:(lia) ltac:(lia) DSF DWF DSW AmF
                  Am_S Am_W ZS2 ZW2 ltac:(fsl Hfr2)
                  ltac:(apply C2; [exact C92 | lia | lia | lia | lia | lia]) ltac:(fsl Hfr2) ltac:(fsl Hfr2)
                  ltac:(fsl Hfr2)
                  ltac:(intros x Hx; apply G2; subst Mpre; apply wbytes_grows, (bm_map_W _ _ _ _ HM); lia)
                  ltac:(intros x Hx; apply G2; subst Mpre; apply wbytes_grows, (bm_map_f _ _ _ _ HM); lia)
                  ltac:(intros x Hx; apply G2; subst Mpre; apply wbytes_grows, (bm_map_S _ _ _ _ HM); lia)
                  (fp_frame472 v RNG FP C) (fp_S v RNG FP) (fp_shS v RNG FP C) (fp_W v RNG FP) (fp_shW v RNG FP))
        as (R4 & MS4 & R4_12 & R4_19 & FR4).
      pose proof (ibmem_rw v (mkB (room_w (b_w b)) (b_i b) o') (setput (room_w (b_w b)) (ir_put (w_r (b_w b))))
                    (room_w (b_w b)) I0 M2 HM2 eq_refl eq_refl eq_refl eq_refl) as HM2'.
      pose proof (ibmem_lit v C (mkB (room_w (b_w b)) (b_i b) o') I0 M2 (code_val here) (ws - 1) HM2' Hm
                    ltac:(lia) ltac:(cbn; lia) ltac:(cbn; lia) ltac:(cbn; lia)) as HM4.
      replace (W + ir_put (w_r (b_w (mkB (room_w (b_w b)) (b_i b) o')))) with W in HM4 by (cbn; lia).
      eexists R4, _, pcb_disp.
      split; [exact (mstepsF_trans s6a_segs RNG _ _ _ MS1 (mstepsF_trans s6a_segs RNG _ _ _ MS2
                       (mstepsF_trans s6a_segs RNG _ _ _ MS3 MS4)))|].
      unfold ll_mem.
      split.
      { apply (ib_mframe_trans v M M2); [exact MF2|].
        (* mfc, one step per sentence *)
        split.
        - intros ? ?. repeat apply wbytes_grows. assumption.
        - intros x N1 N2 N3 N4 N5 N6 N7 N8.
          rewrite !wbytes_inside.
          all: rewrite ?length_Z_to_le_bytes.
          (* the ten goals (a numgoals      ): one per sentence *)
          1: first [reflexivity | cbn [Z.of_nat Pos.of_succ_nat Pos.succ];
                    first [ (clear - N1 N2 N3 N4 N5 N6 N7 N8 Fa1 CW3; lia) | lia_k ] ].
          1: first [reflexivity | cbn [Z.of_nat Pos.of_succ_nat Pos.succ];
                    first [ (clear - N1 N2 N3 N4 N5 N6 N7 N8 Fa1 CW3; lia) | lia_k ] ].
          1: first [reflexivity | cbn [Z.of_nat Pos.of_succ_nat Pos.succ];
                    first [ (clear - N1 N2 N3 N4 N5 N6 N7 N8 Fa1 CW3; lia) | lia_k ] ].
          1: first [reflexivity | cbn [Z.of_nat Pos.of_succ_nat Pos.succ];
                    first [ (clear - N1 N2 N3 N4 N5 N6 N7 N8 Fa1 CW3; lia) | lia_k ] ].
          1: first [reflexivity | cbn [Z.of_nat Pos.of_succ_nat Pos.succ];
                    first [ (clear - N1 N2 N3 N4 N5 N6 N7 N8 Fa1 CW3; lia) | lia_k ] ].
          1: first [reflexivity | cbn [Z.of_nat Pos.of_succ_nat Pos.succ];
                    first [ (clear - N1 N2 N3 N4 N5 N6 N7 N8 Fa1 CW3; lia) | lia_k ] ].
          1: first [reflexivity | cbn [Z.of_nat Pos.of_succ_nat Pos.succ];
                    first [ (clear - N1 N2 N3 N4 N5 N6 N7 N8 Fa1 CW3; lia) | lia_k ] ].
          1: first [reflexivity | cbn [Z.of_nat Pos.of_succ_nat Pos.succ];
                    first [ (clear - N1 N2 N3 N4 N5 N6 N7 N8 Fa1 CW3; lia) | lia_k ] ].
          1: first [reflexivity | cbn [Z.of_nat Pos.of_succ_nat Pos.succ];
                    first [ (clear - N1 N2 N3 N4 N5 N6 N7 N8 Fa1 CW3; lia) | lia_k ] ].
          1: first [reflexivity | cbn [Z.of_nat Pos.of_succ_nat Pos.succ];
                    first [ (clear - N1 N2 N3 N4 N5 N6 N7 N8 Fa1 CW3; lia) | lia_k ] ]. }
      unfold hd2 in DSF, DWF, DSW.
      split; [reflexivity|].
      split; [exists I0; exact HM4|].
      cbn [b_w bset_w].
      (* the goal's room_w is the model's (IbPull6p, through IbA_LenLit3p.len_k_lit_flush); IbOut6a's is IbPull6a's,
         the same body *)
      assert (EL : ir_left (w_r (put_byte (IbPull6p.room_w (b_w b)) (code_val here))) = ws - 1).
      { cbn [put_byte IbPull6p.room_w IbPull6a.room_w w_s w_r wset_r wset_s irset_left irset_put ir_left].
        first [rewrite wrap32_id by (subst ws; lia); reflexivity
              | match goal with |- ?G => idtac "ELGOAL" G end; fail]. }
      split.
      { split; [unfold IBFIX; keepr; rewrite ?R2_2; keepr; repeat split; first [reflexivity | assumption]|].
        split; [keepr; exact R3_26|].
        rewrite R4_19, EL. reflexivity. }
      split.
      { unfold IBVARS. cbv zeta.
        cbn [put_byte IbPull6p.room_w w_r wset_r wset_s irset_left irset_put ir_hold ir_bits ir_have ir_put].
        keepr. destruct HV as (V27 & V18 & V21). split; [exact V27|]. split; [exact V18|]. split; [exact V21|].
        rewrite R4_12. first [f_equal; lia | match goal with |- ?G => idtac "R12GOAL" G end; fail]. }
      rewrite EL. apply cell_write_same; lia.
  Qed.
End Flush.
End FXG.
