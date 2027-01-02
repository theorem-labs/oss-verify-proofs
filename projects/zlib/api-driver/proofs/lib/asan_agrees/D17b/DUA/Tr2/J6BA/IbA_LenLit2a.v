(* ZIB_A, arm group LEN (g-residue,           ): LEN's len_k for a literal with room left, the end of a block and an
   invalid code, over the walk's relation on the dsl ASan image (the twin of                  ): from the symbol's end
   ls_E (IbA_LenSym7a's lsE_post: s9 = here.val, a0 = here.op, s6 = left, IBFIX) to the dispatch, with
   IbA_LenLit1b.ll_room / ll_store, IbA_LenLit1a.ll_eob / ll_bad. The model's len_k cases are P's
   (IbA_LenLit2p, required without Import: its ll_* are P's walks).
   zlib 1.4 (unit-d           ): the entry is IbA_LenSym7a's lsE_post (IBFIXL / IBVARS3S, s3 = left, s4 = &length's
   shadow byte, put in frame 296); the end is the head's pcb_disp after `sd s3,392(s1)`, so each arm's memory ends with
   the frame-392 store (IbMem6a.ibmem_f400) and the registers give IBHEAD / IBVARS (s6 / a2 / s10 reloaded by the
   walks). A literal no longer spills put (a2 = put + 1); IBMEM does not read put at 1.4, so ibmem_rw moves it.
   ibmem_win1L is a copy of IbA_DistCopy3a.ibmem_win1 (seat G's text since the Dist cut): the LEN texts import no
   Dist text. *)
(*                      (A08 speed helper,                                     ):      SPEED EDITION of         's
   published                                   Proof only; no statement changes. At the three `split; [mfc|]` (17.6 /
   8.8 / 3.9 s) the `unfold hd2 in ..` just before moves to just after (the disjunctions were in scope of mfc's lia),
   and mfc is opened: its intros named (x N1 .. N8, ib_mframe's eight outside facts), each side goal trying
   `clear - N1 .. N8 Fa1 Fa2 CW3; lia` before the full lia (IbA_LenLit3a's hand-back 1, the same fix). *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require StackA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Segs6a ShadowE1.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require ShadowSym Callee6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.J6S Require Import InflMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require ZArmsGen.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6BP Require Import IbA_LenSym0p. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6BP Require IbA_LenLit2p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbCtx6a IbLib6a IbRt6a IbMem6a IbStk6a IbWin6a IbIn6a IbFp6a IbA_Sto6a IbA_DistPre IbA_LenSym2a IbA_LenLit1a IbA_LenLit1b.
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

(* a Prop lia does not look into *)
Definition hd2 (P : Prop) : Prop := P.

Local Ltac keepr :=
  repeat match goal with
  | H : forall q, @?P q -> getr ?R' q = getr ?R q |- context [getr ?R' ?r] => rewrite (H r) by reflexivity
  end.
Local Ltac fsl Hfr :=
  apply (ib_fslot _ _); [exact Hfr | unfold ib_fslots; cbn [In]; repeat (first [left; reflexivity | right])].
Local Ltac cellsthru :=
  lazymatch goal with
  | |- cells _ (wbytes _ (zw _) _) _ _ _ _ _ =>
      apply cells_write_other; [cellsthru | ..]; rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ]; lia
  | |- cells _ _ _ _ _ _ _ => assumption
  end.
(* a store chain inside the ranges ib_mframe lets change *)
Local Ltac mfc :=
  split; [intros ? ?; repeat apply wbytes_grows; assumption|];
  intros ? ? ? ? ? ? ? ? ?; rewrite !wbytes_inside; rewrite ?length_Z_to_le_bytes;
  first [reflexivity | cbn [Z.of_nat Pos.of_succ_nat Pos.succ]; lia].
(* a store chain outside the state block and strm->msg (ibmem_sstore's premise) *)
Local Ltac hoc :=
  intros ? ? ?; rewrite !wbytes_inside; rewrite ?length_Z_to_le_bytes;
  first [reflexivity | cbn [Z.of_nat Pos.of_succ_nat Pos.succ]; lia].

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.
Section Lit.
  Variable v : ibcv.
  Hypothesis C : ibctx v.
  Variable RNG : footprint.
  Hypothesis FP : IBFP v RNG.
  Local Abbreviation S := (bc_S v). Local Abbreviation FA := (fa_of (bc_sp v)). Local Abbreviation CP := (bc_CP v).
  Local Abbreviation W := (bc_W v). Local Abbreviation WN := (bc_WN v). Local Abbreviation ZP := (bc_ZP v).
  Local Abbreviation CSP := (bc_CSP v).

  (** a plain store into the window: the model's window takes the blit (a copy of IbA_DistCopy3a.ibmem_win1) *)
  Lemma ibmem_win1L : forall (b : ibst) (I0 : Z) (M : word -> option byte) (d : Z) (bs : list byte) (src : arr)
                             (so : Z),
    IBMEM v b I0 M -> 0 <= d -> d + Z.of_nat (length bs) <= WN ->
    d + Z.of_nat (length bs) <= arr_len (is_window (w_s (b_w b))) ->
    (forall k, 0 <= k < Z.of_nat (length bs) -> bv_unsigned (nth (Z.to_nat k) bs (Z_to_bv 8 0)) = arr_get src (so + k)) ->
    IBMEM v (bset_w b (wset_s (b_w b) (iset_window (w_s (b_w b))
                (arr_blit (is_window (w_s (b_w b))) d src so (Z.of_nat (length bs)))))) I0
      (wbytes M (zw (W + d)) bs).
  Proof using C.
    intros b I0 M d bs src so HM Hd0 HdW Hdl Hsrc.
    pose proof (bx_CSP v C) as (CC'1 & CC'2 & CC'3). pose proof (bx_W v C) as (CW1 & CW2 & CW3).
    pose proof (bx_am v C) as (Am_C & _ & _ & _ & _ & _ & Am_W & _).
    unfold IB_CSTK in Am_C, CC'1.
    assert (CSPm : CSP mod 8 = 0) by (clear - CC'3; Z.div_mod_to_equations; lia).
    apply (ibmem_wcpy v C b I0 M _ d bs src so HM Hd0 HdW Hdl Hsrc).
    - apply agree_out_refl.
    - pose proof (bm_sh _ _ _ _ HM) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Stk).
      pose proof (proj2 (proj1 (stk16_split M CSP CSPm ltac:(lia)) Stk)) as S4.
      unfold Callee6a.AM_STK. unfold StackA.stk_shz0 in S4 |- *.
      eapply ShadowE1.shz0_agree with (F := [(W + d, Z.of_nat (length bs))]); [| | exact S4].
      + apply agree_out_wbytes; [apply agree_out_refl | lia | lia |].
        intros x Hx. cbn [in_franges]. lia.
      + intros x Hx Hin. cbn [in_franges] in Hin. destruct Hin as [Hin|[]].
        assert (AmC4 : amem_rng (CSP - 4096) 4096) by (unfold amem_rng in *; lia).
        exact (no_shadow_in W WN (CSP - 4096) 4096 x Am_W AmC4 ltac:(lia) ltac:(lia) Hx).
    - intros x Hx. apply wbytes_grows, Hx.
    - apply mem_inv_wbytes; [exact (bm_inv _ _ _ _ HM) | lia | lia |].
      intros x Hx. apply (bm_map_W _ _ _ _ HM). lia.
  Qed.

  (** zlib 1.4: IBMEM reads no field of the walk state but the inflate state, the input (next, have, the input
      array) and in() / out()'s states, so any w' that agrees on those keeps it (put / left / hold / bits move) *)
  Lemma ibmem_rw : forall (b : ibst) (w1 w' : iw) (I0 : Z) (M : word -> option byte),
    IBMEM v (bset_w b w1) I0 M -> w_s w' = w_s w1 -> w_c w' = w_c w1 ->
    ir_next (w_r w') = ir_next (w_r w1) -> ir_have (w_r w') = ir_have (w_r w1) ->
    IBMEM v (bset_w b w') I0 M.
  Proof.
    intros b w1 w' I0 M HM E1 E2 E3 E4.
    destruct HM; constructor; cbn [bset_w b_w b_i b_o] in *;
      try rewrite E1; try rewrite E2; try rewrite E3; try rewrite E4; assumption.
  Qed.

  (** a literal's three stores (the byte at put, mode := LEN again, the head's left spill) keep IBMEM for put_byte's
      state (zlib 1.4: put is not stored; 1.3.1 stored put + 1 to frame 288) *)
  Lemma ibmem_lit : forall (b : ibst) (I0 : Z) (M : word -> option byte) (val lf : Z),
    IBMEM v b I0 M -> is_mode (w_s (b_w b)) = LEN -> 0 <= val < 256 -> 0 <= ir_put (w_r (b_w b)) ->
    ir_put (w_r (b_w b)) + 1 <= WN -> ir_put (w_r (b_w b)) + 1 <= arr_len (is_window (w_s (b_w b))) ->
    IBMEM v (bset_w b (put_byte (b_w b) val)) I0
      (wbytes (wbytes (wbytes M (zw (W + ir_put (w_r (b_w b)))) (Z_to_le_bytes 1 val)) (zw (S + 8))
                      (Z_to_le_bytes 4 LEN)) (zw (FA + 392)) (Z_to_le_bytes 8 lf)).
  Proof using C.
    intros b I0 M val lf HM Hm Hv Hp HpW HpL.
    pose proof (bx_sp v C) as (Csp1 & Csp2 & Csp3 & Csp4). pose proof (bx_S v C) as (CS1 & CS2 & CS3).
    pose proof (bx_W v C) as (CW1 & CW2 & CW3). pose proof (bx_ZP v C) as (CZ1 & CZ2 & CZ3).
    pose proof (bx_am v C) as (Am_C & Am_F & Am_N & Am_Z & Am_S & Am_P & Am_W & _).
    pose proof (fa_of_bounds (bc_sp v)) as (Fa1 & Fa2). unfold IB_SAVE in *.
    assert (S47 : S + 7176 <= 2 ^ 47) by (clear - Am_S; unfold amem_rng, SHB, HIGHMEM_LO in Am_S; lia).
    assert (W47 : W + WN <= 2 ^ 47) by (clear - Am_W CW1; unfold amem_rng, SHB, HIGHMEM_LO in Am_W; lia).
    assert (Z47 : ZP + 112 <= 2 ^ 47) by (clear - Am_Z; unfold amem_rng, SHB, HIGHMEM_LO in Am_Z; lia).
    pose proof (bx_d_SW v C) as DSW. pose proof (bx_d_ZS v C) as DZS.
    apply (ibmem_f400 v _ I0 _ lf C).
    pose proof (ibmem_win1L b I0 M (ir_put (w_r (b_w b))) (Z_to_le_bytes 1 val)
                  (arr_make 1 (Z.land val 255)) 0 HM Hp
                  ltac:(rewrite length_Z_to_le_bytes; cbn; lia) ltac:(rewrite length_Z_to_le_bytes; cbn; lia)
                  (IbA_LenLit2p.byte1_fact val Hv)) as HM1.
    match type of HM1 with
    | IBMEM _ (bset_w _ ?w1) _ _ =>
        pose proof (ibmem_rw b w1 (setput w1 (ir_put (w_r (b_w b)) + 1)) I0 _ HM1 eq_refl eq_refl eq_refl eq_refl)
          as HM2
    end.
    match type of HM2 with IBMEM _ ?B _ ?MM => set (B2 := B) in HM2; set (M2 := MM) in HM2 |- * end.
    pose proof (ibmem_sf v _ I0 M2 HM2) as (Smode & Slast & Sws & Swh & Swp & Swin & Stabs & Sarrs).
    destruct (bm_zs _ _ _ _ HM2) as ((ma & Cm) & _).
    assert (SF : ib_sfields v (w_s (b_w B2)) (wbytes M2 (zw (S + 8)) (Z_to_le_bytes 4 LEN))).
    { unfold ib_sfields.
      split; [apply cell_ws; [lia | symmetry; exact Hm | lia | lia]|].
      split; [cthru|]. split; [cthru|]. split; [cthru|]. split; [cthru|]. split; [cellsthru|].
      split.
      { intros Hd. destruct (Stabs Hd) as (T104 & T112 & T120 & T124 & Tc).
        split; [cthru|]. split; [cthru|]. split; [cthru|]. split; [cthru|].
        intros o Ho. specialize (Tc o Ho). cellsthru. }
      arrs_w Sarrs. }
    apply (ibmem_sstore v B2 (put_byte (b_w b) val) I0 M2 _ C HM2).
    - intros x Hx; apply wbytes_grows, Hx.
    - hoc.
    - exact SF.
    - exists ma. cthru.
    - reflexivity.
    - reflexivity.
    - reflexivity.
    - reflexivity.
  Qed.

  (** a literal with room left: the byte at put, put + 1, left - 1; back at the dispatch *)
  Lemma ll_arm_lit_roomA : forall (b : ibst) (I0 : Z) (R : bvmap 5 word) (M : word -> option byte) (here : Z),
    IBMEM v b I0 M -> IBFIXL v R -> IBVARS3S (b_w b) R -> getr R 10 = zw (code_op here) ->
    getr R 19 = zw (ir_left (w_r (b_w b))) -> getr R 20 = zw ((S + 108) / 2 ^ 3 + 2147450880) ->
    cell s6a_segs M (S + 108) 4 (code_val here) -> cell s6a_segs M (FA + 296) 8 (W + ir_put (w_r (b_w b))) ->
    is_mode (w_s (b_w b)) = LEN -> is_length (w_s (b_w b)) = code_val here -> code_op here = 0 -> code_val here < 256 ->
    0 <= ir_put (w_r (b_w b)) -> 0 < ir_left (w_r (b_w b)) < 2 ^ 31 ->
    ir_put (w_r (b_w b)) + ir_left (w_r (b_w b)) <= WN ->
    ir_put (w_r (b_w b)) + ir_left (w_r (b_w b)) <= arr_len (is_window (w_s (b_w b))) ->
    exists R' M' pc', mstepsF s6a_segs RNG (mkst R (zw ls_E) M s6a_rom) (mkst R' (zw pc') M' s6a_rom)
      /\ ib_arm_post v (match len_k here b with BOk _ _ b2 => BOk bool true b2 | BOut _ b2 => BOut bool b2 end)
                     M R' M' pc'.
  Proof using C FP.
    intros b I0 R M here HM HF HV G10 G19 G20 C92 C296 Hm Hlen Hop Hval Hp Hl HpN HpL.
    pose proof (bx_sp v C) as (Csp1 & Csp2 & Csp3 & Csp4). pose proof (bx_S v C) as (CS1 & CS2 & CS3).
    pose proof (bx_CP v C) as (CC1 & CC2 & CC3). pose proof (bx_W v C) as (CW1 & CW2 & CW3).
    pose proof (bx_am v C) as (Am_C & Am_F & Am_N & Am_Z & Am_S & Am_P & Am_W & _).
    pose proof (fa_of_bounds (bc_sp v)) as (Fa1 & Fa2). unfold IB_SAVE in *.
    assert (S47 : S + 7176 <= 2 ^ 47) by (clear - Am_S; unfold amem_rng, SHB, HIGHMEM_LO in Am_S; lia).
    assert (W47 : W + WN <= 2 ^ 47) by (clear - Am_W CW1; unfold amem_rng, SHB, HIGHMEM_LO in Am_W; lia).
    assert (AmF : amem_rng FA 472) by (clear - Am_F Fa1 Fa2; unfold amem_rng in *; lia).
    assert (DSF : hd2 (S + 7176 <= FA \/ FA + 472 <= S)).
    { unfold hd2. assert (P : forall x, S <= x < S + 7176 -> ~ (FA <= x < FA + (bc_sp v - FA))).
      { intros x Hx. pose proof (proj1 (proj2 (bx_d_sS v C x Hx))) as H. lia. }
      pose proof (ptw_iv S 7176 FA (bc_sp v - FA) ltac:(lia) ltac:(lia) P). lia. }
    assert (DWF : hd2 (W + WN <= FA \/ FA + 472 <= W)).
    { unfold hd2. assert (P : forall x, W <= x < W + WN -> ~ (FA <= x < FA + (bc_sp v - FA))).
      { intros x Hx. pose proof (proj1 (proj2 (bx_d_sW v C x Hx))) as H. lia. }
      pose proof (ptw_iv W WN FA (bc_sp v - FA) ltac:(lia) ltac:(lia) P). lia. }
    assert (DSW : hd2 (S + 7176 <= W \/ W + WN <= S)) by exact (bx_d_SW v C).
    pose proof (bx_ZP v C) as (CZ1 & CZ2 & CZ3).
    assert (Z47 : ZP + 112 <= 2 ^ 47) by (clear - Am_Z; unfold amem_rng, SHB, HIGHMEM_LO in Am_Z; lia).
    pose proof HF as (F2 & F8 & F9 & F23 & F25 & F3 & F4).
    pose proof (bm_fr _ _ _ _ HM) as Hfr.
    pose proof (bm_sh _ _ _ _ HM) as (_ & _ & ZS & _ & _ & ZW & _).
    pose proof (code_val_range here) as Rv.
    rewrite Hop in G10.
    destruct (ll_room RNG M R FA ZP (W + ir_put (w_r (b_w b))) (ir_left (w_r (b_w b))) F9 G10 G19 ltac:(lia) ltac:(lia)
                ltac:(lia) Hl ltac:(fsl Hfr) C296 ltac:(fsl Hfr) (fp_frame472 v RNG FP C))
      as (R1 & MS1 & R1_22 & R1_13 & R1_26 & FR1).
    destruct (ll_store M R1 FA S W WN (W + ir_put (w_r (b_w b))) (ir_left (w_r (b_w b))) (code_val here) RNG
                ltac:(keepr; exact F9) R1_13 ltac:(keepr; exact G19) ltac:(keepr; exact G20) ltac:(keepr; exact F25)
                ltac:(lia) ltac:(lia) CS3 ltac:(lia) ltac:(lia) W47 ltac:(lia) Hl ltac:(lia) DSF DWF DSW AmF Am_S Am_W
                ZS ZW ltac:(fsl Hfr) C92 ltac:(fsl Hfr) ltac:(fsl Hfr) ltac:(fsl Hfr)
                ltac:(intros x Hx; apply (bm_map_W _ _ _ _ HM); lia)
                ltac:(intros x Hx; apply (bm_map_f _ _ _ _ HM); lia)
                ltac:(intros x Hx; apply (bm_map_S _ _ _ _ HM); lia)
                (fp_frame472 v RNG FP C) (fp_S v RNG FP) (fp_shS v RNG FP C) (fp_W v RNG FP) (fp_shW v RNG FP))
      as (R2 & MS2 & R2_12 & R2_19 & FR2).
    rewrite (IbA_LenLit2p.len_k_lit_room b here Hop ltac:(lia)), Hlen.
    pose proof (ibmem_lit b I0 M (code_val here) (ir_left (w_r (b_w b)) - 1) HM Hm ltac:(lia) Hp ltac:(lia) ltac:(lia))
      as HM3.
    eexists R2, _, pcb_disp. split; [exact (mstepsF_trans s6a_segs RNG _ _ _ MS1 MS2)|].
    unfold ll_mem.
    split.
    { (* (speed edition) mfc opened: named intros, each side goal's lia over the eight outside facts first *)
      split; [intros ? ?; repeat apply wbytes_grows; assumption|].
      intros x N1 N2 N3 N4 N5 N6 N7 N8. rewrite !wbytes_inside.
      all: rewrite ?length_Z_to_le_bytes.
      all: first [reflexivity | cbn [Z.of_nat Pos.of_succ_nat Pos.succ];
                  first [ (clear - N1 N2 N3 N4 N5 N6 N7 N8 Fa1 Fa2 CW3; lia) | lia ] ]. }
    unfold hd2 in DSF, DWF, DSW.
    split; [reflexivity|].
    split; [exists I0; exact HM3|].
    cbn [b_w bset_w].
    assert (EL : ir_left (w_r (put_byte (b_w b) (code_val here))) = ir_left (w_r (b_w b)) - 1)
      by (cbn [put_byte w_r irset_left irset_put ir_left]; rewrite wrap32_id by lia; reflexivity).
    split.
    { split; [unfold IBFIX; keepr; repeat split; assumption|]. split; [keepr; exact R1_26|].
      rewrite R2_19, EL. reflexivity. }
    split.
    { unfold IBVARS. cbv zeta. cbn [put_byte w_r irset_left irset_put ir_hold ir_bits ir_have]. keepr.
      destruct HV as (V27 & V18 & V21). split; [exact V27|]. split; [exact V18|]. split; [exact V21|].
      rewrite R2_12. cbn [put_byte w_r irset_left irset_put ir_put].
      first [f_equal; lia | match goal with |- ?G => idtac "R12GOAL" G end; fail]. }
    rewrite EL. apply cell_write_same; lia.
  Qed.

  (** the end of the block: mode := TYPE *)
  Lemma ll_arm_eobA : forall (b : ibst) (I0 : Z) (R : bvmap 5 word) (M : word -> option byte) (here : Z),
    IBMEM v b I0 M -> IBFIXL v R -> IBVARS3S (b_w b) R -> getr R 10 = zw (code_op here) ->
    getr R 19 = zw (ir_left (w_r (b_w b))) -> cell s6a_segs M (FA + 296) 8 (W + ir_put (w_r (b_w b))) ->
    0 <= ir_left (w_r (b_w b)) < 2 ^ 31 -> 0 <= ir_put (w_r (b_w b)) <= WN ->
    code_op here <> 0 -> Z.land (code_op here) 32 <> 0 ->
    exists R' M' pc', mstepsF s6a_segs RNG (mkst R (zw ls_E) M s6a_rom) (mkst R' (zw pc') M' s6a_rom)
      /\ ib_arm_post v (match len_k here b with BOk _ _ b2 => BOk bool true b2 | BOut _ b2 => BOut bool b2 end)
                     M R' M' pc'.
  Proof using C FP.
    intros b I0 R M here HM HF HV G10 G19 C296 Hl Hp H0 H32.
    pose proof (bx_sp v C) as (Csp1 & Csp2 & Csp3 & Csp4). pose proof (bx_S v C) as (CS1 & CS2 & CS3).
    pose proof (bx_CP v C) as (CC1 & CC2 & CC3). pose proof (bx_W v C) as (CW1 & CW2 & CW3).
    pose proof (bx_ZP v C) as (CZ1 & CZ2 & CZ3).
    pose proof (bx_am v C) as (Am_C & Am_F & Am_N & Am_Z & Am_S & Am_P & Am_W & _).
    pose proof (fa_of_bounds (bc_sp v)) as (Fa1 & Fa2). unfold IB_SAVE in *.
    assert (S47 : S + 7176 <= 2 ^ 47) by (clear - Am_S; unfold amem_rng, SHB, HIGHMEM_LO in Am_S; lia).
    assert (W47 : W + WN <= 2 ^ 47) by (clear - Am_W CW1; unfold amem_rng, SHB, HIGHMEM_LO in Am_W; lia).
    assert (Z47 : ZP + 112 <= 2 ^ 47) by (clear - Am_Z; unfold amem_rng, SHB, HIGHMEM_LO in Am_Z; lia).
    assert (AmF : amem_rng FA 472) by (clear - Am_F Fa1 Fa2; unfold amem_rng in *; lia).
    assert (DSF : hd2 (S + 7176 <= FA \/ FA + 472 <= S)).
    { unfold hd2. assert (P : forall x, S <= x < S + 7176 -> ~ (FA <= x < FA + (bc_sp v - FA))).
      { intros x Hx. pose proof (proj1 (proj2 (bx_d_sS v C x Hx))) as H. lia. }
      pose proof (ptw_iv S 7176 FA (bc_sp v - FA) ltac:(lia) ltac:(lia) P). lia. }
    pose proof (bx_d_SW v C) as DSW. pose proof (bx_d_ZS v C) as DZS.
    pose proof HF as (F2 & F8 & F9 & F23 & F25 & F3 & F4).
    pose proof (bm_fr _ _ _ _ HM) as Hfr.
    pose proof (bm_sh _ _ _ _ HM) as (_ & _ & ZS & _).
    pose proof (code_op_range here) as Rop.
    assert (Sh8 : cell s6a_segs M (shadow_of (S + 8)) 1 0)
      by (apply (shz0_cell s6a_segs M S 7176); [lia | lia | lia | exact ZS | lia]).
    destruct (ll_eob RNG M R FA S ZP (W + ir_put (w_r (b_w b))) (code_op here) (ir_left (w_r (b_w b))) F9 G10 G19
                ltac:(lia) ltac:(lia) CS3 ltac:(lia) ltac:(lia) Hl ltac:(lia) H32 DSF Am_S AmF ltac:(fsl Hfr) C296
                ltac:(fsl Hfr) ltac:(fsl Hfr) Sh8 ltac:(fsl Hfr) ltac:(fsl Hfr)
                ltac:(intros x Hx; apply (bm_map_S _ _ _ _ HM); lia)
                ltac:(intros x Hx; apply (bm_map_f _ _ _ _ HM); lia)
                (fp_frame472 v RNG FP C) (fp_S v RNG FP) (fp_shS v RNG FP C))
      as (R1 & MS1 & R1_22 & R1_12 & R1_26 & FR1).
    rewrite (IbA_LenLit2p.len_k_eob b here H0 H32).
    pose proof (ibmem_sf v _ I0 M HM) as (Smode & Slast & Sws & Swh & Swp & Swin & Stabs & Sarrs).
    destruct (bm_zs _ _ _ _ HM) as ((ma & Cm) & _).
    exists R1, (wbytes (wbytes M (zw (S + 8)) (Z_to_le_bytes 4 TYPE)) (zw (FA + 392))
                       (Z_to_le_bytes 8 (ir_left (w_r (b_w b))))), pcb_disp.
    split; [exact MS1|].
    split.
    { (* (speed edition) mfc opened: named intros, each side goal's lia over the eight outside facts first *)
      split; [intros ? ?; repeat apply wbytes_grows; assumption|].
      intros x N1 N2 N3 N4 N5 N6 N7 N8. rewrite !wbytes_inside.
      all: rewrite ?length_Z_to_le_bytes.
      all: first [reflexivity | cbn [Z.of_nat Pos.of_succ_nat Pos.succ];
                  first [ (clear - N1 N2 N3 N4 N5 N6 N7 N8 Fa1 Fa2 CW3; lia) | lia ] ]. }
    unfold hd2 in DSF.
    split; [reflexivity|].
    split.
    { exists I0. apply (ibmem_f400 v _ I0 _ _ C). apply (ibmem_sstore v b _ I0 M _ C HM).
      - intros x Hx; apply wbytes_grows, Hx.
      - hoc.
      - unfold ib_sfields. cbn [wset_s w_s iset_mode is_mode is_last is_wsize is_whave is_window].
        split; [cthru|]. split; [cthru|]. split; [cthru|]. split; [cthru|]. split; [cthru|]. split; [cellsthru|].
        split; [intros Hd; unfold TYPE, LEN in Hd; lia|].
        apply (ibarrs_same v (w_s (b_w b))); [reflexivity .. |]. arrs_w Sarrs.
      - exists ma. cthru.
      - reflexivity.
      - reflexivity.
      - reflexivity.
      - reflexivity. }
    cbn [b_w bset_w].
    split.
    { split; [unfold IBFIX; keepr; repeat split; assumption|]. split; [exact R1_26|]. cbn [wset_s w_r]. keepr.
      exact G19. }
    split.
    { unfold IBVARS. cbv zeta. cbn [wset_s w_r]. keepr.
      destruct HV as (V27 & V18 & V21). split; [exact V27|]. split; [exact V18|]. split; [exact V21 | exact R1_12]. }
    cbn [wset_s w_r]. apply cell_write_same; lia.
  Qed.

  (** an invalid code: strm->msg, mode := BAD *)
  Lemma ll_arm_badA : forall (b : ibst) (I0 : Z) (R : bvmap 5 word) (M : word -> option byte) (here : Z),
    IBMEM v b I0 M -> IBFIXL v R -> IBVARS3S (b_w b) R -> getr R 10 = zw (code_op here) ->
    getr R 19 = zw (ir_left (w_r (b_w b))) -> cell s6a_segs M (FA + 296) 8 (W + ir_put (w_r (b_w b))) ->
    0 <= ir_left (w_r (b_w b)) < 2 ^ 31 -> 0 <= ir_put (w_r (b_w b)) <= WN ->
    code_op here <> 0 -> Z.land (code_op here) 32 = 0 -> Z.land (code_op here) 64 <> 0 ->
    exists R' M' pc', mstepsF s6a_segs RNG (mkst R (zw ls_E) M s6a_rom) (mkst R' (zw pc') M' s6a_rom)
      /\ ib_arm_post v (match len_k here b with BOk _ _ b2 => BOk bool true b2 | BOut _ b2 => BOut bool b2 end)
                     M R' M' pc'.
  Proof using C FP.
    intros b I0 R M here HM HF HV G10 G19 C296 Hl Hp H0 H32 H64.
    pose proof (bx_sp v C) as (Csp1 & Csp2 & Csp3 & Csp4). pose proof (bx_S v C) as (CS1 & CS2 & CS3).
    pose proof (bx_CP v C) as (CC1 & CC2 & CC3). pose proof (bx_W v C) as (CW1 & CW2 & CW3).
    pose proof (bx_ZP v C) as (CZ1 & CZ2 & CZ3).
    pose proof (bx_am v C) as (Am_C & Am_F & Am_N & Am_Z & Am_S & Am_P & Am_W & _).
    pose proof (fa_of_bounds (bc_sp v)) as (Fa1 & Fa2). unfold IB_SAVE in *.
    assert (S47 : S + 7176 <= 2 ^ 47) by (clear - Am_S; unfold amem_rng, SHB, HIGHMEM_LO in Am_S; lia).
    assert (W47 : W + WN <= 2 ^ 47) by (clear - Am_W CW1; unfold amem_rng, SHB, HIGHMEM_LO in Am_W; lia).
    assert (Z47 : ZP + 112 <= 2 ^ 47) by (clear - Am_Z; unfold amem_rng, SHB, HIGHMEM_LO in Am_Z; lia).
    assert (AmF : amem_rng FA 472) by (clear - Am_F Fa1 Fa2; unfold amem_rng in *; lia).
    assert (DSF : hd2 (S + 7176 <= FA \/ FA + 472 <= S)).
    { unfold hd2. assert (P : forall x, S <= x < S + 7176 -> ~ (FA <= x < FA + (bc_sp v - FA))).
      { intros x Hx. pose proof (proj1 (proj2 (bx_d_sS v C x Hx))) as H. lia. }
      pose proof (ptw_iv S 7176 FA (bc_sp v - FA) ltac:(lia) ltac:(lia) P). lia. }
    assert (DZF : hd2 (ZP + 112 <= FA \/ FA + 472 <= ZP)).
    { unfold hd2. assert (P : forall x, ZP <= x < ZP + 112 -> ~ (FA <= x < FA + (bc_sp v - FA))).
      { intros x Hx. pose proof (proj1 (proj2 (bx_d_sZ v C x Hx))) as H. lia. }
      pose proof (ptw_iv ZP 112 FA (bc_sp v - FA) ltac:(lia) ltac:(lia) P). lia. }
    pose proof (bx_d_SW v C) as DSW. pose proof (bx_d_ZS v C) as DZS.
    pose proof HF as (F2 & F8 & F9 & F23 & F25 & F3 & F4).
    pose proof (bm_fr _ _ _ _ HM) as Hfr.
    pose proof (bm_sh _ _ _ _ HM) as (_ & _ & ZS & ZZ & _).
    pose proof (code_op_range here) as Rop.
    assert (Sh8 : cell s6a_segs M (shadow_of (S + 8)) 1 0)
      by (apply (shz0_cell s6a_segs M S 7176); [lia | lia | lia | exact ZS | lia]).
    assert (ShZ : cell s6a_segs M (shadow_of (ZP + 48)) 1 0)
      by (apply (shz0_cell s6a_segs M ZP 112); [lia | lia | lia | exact ZZ | lia]).
    destruct (ll_bad RNG M R FA S ZP (W + ir_put (w_r (b_w b))) (code_op here) (ir_left (w_r (b_w b))) F9 G10 G19
                ltac:(lia) ltac:(lia) CS3 ltac:(lia) CZ3 ltac:(lia) Hl
                ltac:(lia) H32 H64 DSF DZS DZF Am_S Am_Z AmF ltac:(fsl Hfr) C296 ltac:(fsl Hfr) ltac:(fsl Hfr) ShZ
                ltac:(fsl Hfr) ltac:(fsl Hfr) Sh8 ltac:(fsl Hfr) ltac:(fsl Hfr)
                ltac:(intros x Hx; apply (bm_map_Z _ _ _ _ HM); lia)
                ltac:(intros x Hx; apply (bm_map_S _ _ _ _ HM); lia)
                ltac:(intros x Hx; apply (bm_map_f _ _ _ _ HM); lia)
                (fp_frame472 v RNG FP C) (fp_S v RNG FP) (fp_shS v RNG FP C) (fp_ZP v RNG FP) (fp_shZP v RNG FP C))
      as (R1 & MS1 & R1_22 & R1_12 & R1_26 & FR1).
    rewrite (IbA_LenLit2p.len_k_bad b here H0 H32 H64).
    pose proof (ibmem_sf v _ I0 M HM) as (Smode & Slast & Sws & Swh & Swp & Swin & Stabs & Sarrs).
    pose proof (bx_d_ZW v C) as DZW.
    exists R1, (wbytes (wbytes (wbytes M (zw (ZP + 48)) (Z_to_le_bytes 8 AddrA.d_infback____str__9)) (zw (S + 8))
                               (Z_to_le_bytes 4 BAD)) (zw (FA + 392)) (Z_to_le_bytes 8 (ir_left (w_r (b_w b))))),
      pcb_disp.
    split; [exact MS1|].
    split.
    { (* (speed edition) mfc opened: named intros, each side goal's lia over the eight outside facts first *)
      split; [intros ? ?; repeat apply wbytes_grows; assumption|].
      intros x N1 N2 N3 N4 N5 N6 N7 N8. rewrite !wbytes_inside.
      all: rewrite ?length_Z_to_le_bytes.
      all: first [reflexivity | cbn [Z.of_nat Pos.of_succ_nat Pos.succ];
                  first [ (clear - N1 N2 N3 N4 N5 N6 N7 N8 Fa1 Fa2 CW3; lia) | lia ] ]. }
    unfold hd2 in DSF, DZF.
    split; [reflexivity|].
    split.
    { exists I0. apply (ibmem_f400 v _ I0 _ _ C). apply (ibmem_sstore v b _ I0 M _ C HM).
      - intros x Hx; apply wbytes_grows, wbytes_grows, Hx.
      - hoc.
      - unfold ib_sfields.
        cbn [IbA_LenLit2p.ll_badw wset_s wset_c w_s iset_mode is_mode is_last is_wsize is_whave is_window].
        split; [cthru|]. split; [cthru|]. split; [cthru|]. split; [cthru|]. split; [cthru|]. split; [cellsthru|].
        split; [intros Hd; unfold BAD, LEN in Hd; lia|].
        apply (ibarrs_same v (w_s (b_w b))); [reflexivity .. |]. arrs_w Sarrs.
      - exists AddrA.d_infback____str__9. cthru.
      - reflexivity.
      - reflexivity.
      - reflexivity.
      - reflexivity. }
    cbn [b_w bset_w].
    split.
    { split; [unfold IBFIX; keepr; repeat split; assumption|]. split; [exact R1_26|].
      cbn [IbA_LenLit2p.ll_badw wset_s wset_c w_r]. keepr. exact G19. }
    split.
    { unfold IBVARS. cbv zeta. cbn [IbA_LenLit2p.ll_badw wset_s wset_c w_r]. keepr.
      destruct HV as (V27 & V18 & V21). split; [exact V27|]. split; [exact V18|]. split; [exact V21 | exact R1_12]. }
    cbn [IbA_LenLit2p.ll_badw wset_s wset_c w_r]. apply cell_write_same; lia.
  Qed.
End Lit.
End FXG.
