(* ZIB_A, arm group LEN (g-residue,           ): a length symbol's extra bits over the walk's relation on the dsl ASan
   image (the twin of                 's ds_lx): from the symbol's end ls_E (a0 = op) through extra = op & 15
   (state + 100, IbA_LenExt1a.lx_entry; frame 176 := its shadow address), NEEDBITS(extra) (IbA_LenExt2a.lx_loop) and
   length += BITS(extra) (IbA_LenExt1a.lx_add), to the distance code dist_S (+0x1b88); or a dry input at in(), which
   answers 0 (in() has nothing left) and goes on to inf_leave (IbIn6a.ib_in_null_at). The model is back_extra_am addL
   (J6BP/IbA_Dist0p, P's model lemmas).
   zlib 1.4 (unit-d           ): the entry is IbA_LenSa.dist_entryA's 1.4 shape (IBFIXL / IBVARS3S, s4 = &length's
   shadow byte, put in frame 296, left in frame 392); extra = op & 15 at S + 116, its shadow address in a3 and in
   frame 344; s8 = &distbits (S + 140) on every length path, so the post at dist_S (+ 0x1b48, IbA_DistPre) states
   x24 = S + 140 (G's ds_entry premise), x26 = in(), x19 = S + 116, x20 = &length's shadow byte and IBFIX (the
   dispatch at ls_E reloaded s6). A dry input: in()'s return (+ 0x1990) first reloads a3 from frame 344, so the leave
   is walked here (lx_null_leave: IbIn6a.in_null_call, IbA_LenExt1b.lx_ret_null, IbIn6a.in_fail_run) in place of
   IbIn6a.ib_in_null_at. ibmem_extst and lxA_leave_post live in IbA_DistPre since the Dist cut. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState InflateArms InfBack InflateGarbBase.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Segs6a ShadowE1.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.J6S Require Import InflMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require ZArmsGen.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6BP Require Import IbA_LenSym0p IbA_Dist0p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6BP Require IbA_LenSym5p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbCtx6a IbLib6a IbMem6a IbIn6a IbPull6a IbWin6a IbFp6a IbFscr6a IbA_Sto6a IbA_DistPre IbA_LenSym2a IbA_LenExt1a IbA_LenExt1b IbA_LenExt2a.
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
(* agree_out across a store inside the franges *)
Local Ltac agw :=
  apply agree_out_wbytes; [| lia | rewrite ?length_Z_to_le_bytes; lia
                          | rewrite ?length_Z_to_le_bytes; intros ? ?; cbn [in_franges]; cbn [Z.of_nat Pos.of_succ_nat Pos.succ] in *; lia].

(* extra = op & 15 in the state *)
Definition lxw (op : Z) (w : iw) : iw := wset_s w (iset_extra (w_s w) (Z.land op 15)).

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.
Section Lx.
  Variable v : ibcv.
  Hypothesis C : ibctx v.
  Variable RNG : footprint.
  Hypothesis FP : IBFP v RNG.
  Local Abbreviation S := (bc_S v). Local Abbreviation FA := (fa_of (bc_sp v)).
  Local Abbreviation NF := (bc_NF v). Local Abbreviation CP := (bc_CP v). Local Abbreviation W := (bc_W v).
  Local Abbreviation WN := (bc_WN v). Local Abbreviation CSP := (bc_CSP v).
  Local Ltac zl := cbn [Z.of_nat Pos.of_succ_nat Pos.succ] in *; lia.

  (* at the distance code (zlib 1.4) *)
  Definition lxA_post (b : ibst) (I0 : Z) (w2 : iw) (M : word -> option byte) (R1 : bvmap 5 word)
             (M1 : word -> option byte) : Prop :=
    ib_mframe v M M1 /\ IBMEM v (bset_w b w2) I0 M1 /\ IBFIX v R1 /\ IBVARS3S w2 R1
    /\ getr R1 26 = zw AddrA.f_ib_in /\ getr R1 24 = zw (S + 140) /\ getr R1 19 = zw (S + 116)
    /\ getr R1 20 = zw ((S + 108) / 2 ^ 3 + 2147450880)
    /\ agree_out [(S + 108, 4); (S + 116, 4); (FA + 344, 8); (NF + 32, 8)] M M1
    /\ cell s6a_segs M1 (S + 108) 4 (is_length (w_s w2))
    /\ cell s6a_segs M1 (FA + 344) 8 ((S + 116) / 2 ^ 3 + 2147450880)
    /\ cell s6a_segs M1 (FA + 296) 8 (W + ir_put (w_r w2)) /\ cell s6a_segs M1 (FA + 392) 8 (ir_left (w_r w2))
    /\ w_c w2 = w_c (b_w b) /\ ir_put (w_r w2) = ir_put (w_r (b_w b)) /\ ir_left (w_r w2) = ir_left (w_r (b_w b))
    /\ is_mode (w_s w2) = is_mode (w_s (b_w b)) /\ is_wsize (w_s w2) = is_wsize (w_s (b_w b))
    /\ is_whave (w_s w2) = is_whave (w_s (b_w b)) /\ is_window (w_s w2) = is_window (w_s (b_w b))
    /\ is_distcode (w_s w2) = is_distcode (w_s (b_w b)) /\ is_distbits (w_s w2) = is_distbits (w_s (b_w b))
    /\ is_codes (w_s w2) = is_codes (w_s (b_w b))
    /\ 3 <= is_length (w_s w2) <= 258
    /\ 0 <= ir_hold (w_r w2) < 2 ^ ir_bits (w_r w2) /\ 0 <= ir_bits (w_r w2) < 64
    /\ (forall j, 0 <= j < ir_have (w_r w2) -> 0 <= arr_get (ic_input (w_c w2)) (ir_next (w_r w2) + j) < 256).

  (** in() answered nothing in the extra bits' NEEDBITS: its return reloads a3 from frame 344 (zlib 1.4), then the
      first stub + 0x2720 and inf_leave; IbIn6a.ib_in_null_at's post (IbA_DistPre.lxA_leave_post) *)
  (* zlib 1.4, "IBFIX set": the stub + 0x2720 leaves s6 alone and inf_leave stores through it, so s6 = strm (IBFIX)
     is a premise here; the walk from ls_E reloaded it (+ 0x1930 `ld s6,264(s1)`, IbA_LenExt1a.lx_entry) *)
  Lemma lx_null_leave : forall (b : ibst) (w : iw) (I : Z) (R : bvmap 5 word) (M Mb : word -> option byte),
    IBMEM v (bset_w b w) I M -> IBFIX v R -> ir_have (w_r w) = 0 ->
    cell s6a_segs M (FA + 392) 8 (ir_left (w_r w)) ->
    cell s6a_segs M (FA + 344) 8 ((S + 116) / 2 ^ 3 + 2147450880) ->
    getr R 10 = zw CP -> getr R 11 = zw (NF + 32) -> getr R 1 = zw lx_R ->
    snd (ZArmsGen.ib_in (b_i b)) = [] -> zlength (snd (b_i b)) < 2 ^ 31 -> ib_mframe v Mb M ->
    exists R' M', mstepsF s6a_segs RNG (mkst R (zw AddrA.f_ib_in) M s6a_rom) (mkst R' (zw pcb_leave) M' s6a_rom)
      /\ lxA_leave_post v b w Mb R' M'.
  Proof using C FP.
    intros b w I R M Mb HM HF Hh0 CL C344 G10 G11 G1 Hn Hz MFb.
    pose proof (bx_NF v C) as (CNF1 & CNF2 & CNF3). pose proof (bx_CSP v C) as (CC'1 & CC'2 & CC'3).
    pose proof (bx_sp v C) as (Csp1 & Csp2 & Csp3 & Csp4). pose proof (bx_S v C) as (CS1 & CS2 & CS3).
    pose proof (fa_of_bounds (bc_sp v)) as (Fa1 & Fa2).
    pose proof HF as (F2 & F8 & F9 & F23 & F25 & F3 & F4 & F22).
    pose proof (bx_am v C) as (Am_C & Am_F & Am_N & Am_Z & Am_S & _).
    assert (S47 : S + 7176 <= 2 ^ 47) by (clear - Am_S; unfold amem_rng, SHB, HIGHMEM_LO in Am_S; lia).
    assert (B116 : 0 <= (S + 116) / 2 ^ 3 < 2 ^ 57) by (split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]).
    destruct (in_null_call v C RNG FP lx_R b w I R M lx_R_ret HM F2 G10 G11 G1 Hn Hz) as (R2 & MS2 & R2_10 & FR2).
    set (M1 := wbytes M (zw (CSP - 8)) (Z_to_le_bytes 8 (bv_unsigned (zw lx_R)))) in *.
    pose proof (bx_d_fC v C) as DfC. pose proof (bx_d_fN v C) as DfN. unfold IB_CSTK, IB_NFR, IB_SAVE in *.
    assert (C344' : cell s6a_segs M1 (FA + 344) 8 ((S + 116) / 2 ^ 3 + 2147450880))
      by (subst M1; apply cell_write_other; [exact C344 | ..]; rewrite ?length_Z_to_le_bytes;
          cbn [Z.of_nat Pos.of_succ_nat Pos.succ]; lia).
    destruct (lx_ret_null RNG M1 R2 FA ((S + 116) / 2 ^ 3 + 2147450880) R2_10
                ltac:(rewrite FR2 by reflexivity; exact F9) ltac:(lia) ltac:(lia) C344' (fp_frame472 v RNG FP C))
      as (R3 & MS3 & R3_13 & FR3).
    destruct (in_fail_run RNG M1 R3 (NF + 32) ltac:(rewrite FR3, FR2 by reflexivity; exact F23) ltac:(lia)
                ltac:(intros x Hx; apply wbytes_grows, (bm_map_N _ _ _ _ HM); unfold IB_NFR; lia)
                (fp_nfslot v RNG FP))
      as (R4 & MS4 & R4_21 & R4_24 & R4_19 & FR4).
    set (M' := wbytes M1 (zw (NF + 32)) (Z_to_le_bytes 8 0)).
    exists R4, M'.
    split; [exact (mstepsF_trans s6a_segs RNG _ _ _ MS2 (mstepsF_trans s6a_segs RNG _ _ _ MS3 MS4))|].
    unfold lxA_leave_post.
    split.
    { eapply ib_mframe_trans; [exact MFb|].
      split; [intros x Hx; apply wbytes_grows, wbytes_grows, Hx|].
      intros x X1 X2 X3 X4 X5 X6 X7 X8. subst M' M1.
      rewrite !wbytes_inside; rewrite ?length_Z_to_le_bytes; try reflexivity; unfold IB_CSTK in *; lia. }
    split.
    { subst M'. pose proof (ibmem_cslot v _ I M (CSP - 8) (Z_to_le_bytes 8 (bv_unsigned (zw lx_R))) C HM
                              ltac:(unfold IB_CSTK; lia) ltac:(rewrite length_Z_to_le_bytes; cbn; lia)) as HM1.
      exact (ibmem_null v (bset_w b w) I M1 Z_BUF_ERROR C HM1). }
    split.
    { unfold IBFIX. rewrite !FR4, !FR3, !FR2 by reflexivity. repeat split; assumption. }
    split.
    { unfold IBVARSL. cbn [set_ret null_in w_r wset_r wset_c irset_ret irset_have irset_next ir_have]. exact R4_21. }
    split.
    { subst M' M1. cbn [set_ret null_in w_r wset_r wset_c irset_ret irset_have irset_next ir_left].
      apply cell_write_other; [apply cell_write_other; [exact CL | ..] | ..];
        rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ]; lia. }
    cbn [set_ret null_in w_r wset_r wset_c irset_ret irset_have irset_next ir_ret]. unfold Z_BUF_ERROR, Z_STREAM_END.
    split; [exact R4_19 | exact R4_24].
  Qed.

  Lemma ds_lxA : forall (b : ibst) (I0 : Z) (R : bvmap 5 word) (M : word -> option byte) (op : Z),
    IBMEM v b I0 M -> IBFIXL v R -> IBVARS3S (b_w b) R -> getr R 10 = zw op ->
    getr R 20 = zw ((S + 108) / 2 ^ 3 + 2147450880) ->
    cell s6a_segs M (S + 108) 4 (is_length (w_s (b_w b))) ->
    cell s6a_segs M (FA + 296) 8 (W + ir_put (w_r (b_w b))) -> 0 <= ir_put (w_r (b_w b)) <= WN ->
    cell s6a_segs M (FA + 392) 8 (ir_left (w_r (b_w b))) ->
    16 <= op <= 21 -> Z.land op 32 = 0 -> Z.land op 64 = 0 ->
    3 <= is_length (w_s (b_w b)) -> is_length (w_s (b_w b)) + 2 ^ (op - 16) - 1 <= 258 ->
    0 <= ir_hold (w_r (b_w b)) < 2 ^ ir_bits (w_r (b_w b)) -> 0 <= ir_bits (w_r (b_w b)) < 64 ->
    (forall j, 0 <= j < ir_have (w_r (b_w b)) ->
               0 <= arr_get (ic_input (w_c (b_w b))) (ir_next (w_r (b_w b)) + j) < 256) ->
    snd (ZArmsGen.ib_in (b_i b)) = [] -> zlength (snd (b_i b)) < 2 ^ 31 ->
    (exists w2 R1 M1, back_extra_am addL (lxw op (b_w b)) = ARun tt w2
       /\ mstepsF s6a_segs RNG (mkst R (zw ls_E) M s6a_rom) (mkst R1 (zw dist_S) M1 s6a_rom)
       /\ lxA_post b I0 w2 M R1 M1)
    \/ (exists w2 R1 M1, back_extra_am addL (lxw op (b_w b)) = ALeave w2
       /\ mstepsF s6a_segs RNG (mkst R (zw ls_E) M s6a_rom) (mkst R1 (zw pcb_leave) M1 s6a_rom)
       /\ lxA_leave_post v b w2 M R1 M1).
  Proof using C FP.
    intros b I0 R M op HM HF HV G10 G20 Clen C296 Hput C400 Hop H32 H64 Hl3 Hl258 Hh Hb Hin Hn Hz.
    pose proof (bx_sp v C) as (Csp1 & Csp2 & Csp3 & Csp4). pose proof (bx_S v C) as (CS1 & CS2 & CS3).
    pose proof (bx_NF v C) as (CNF1 & CNF2 & CNF3). pose proof (bx_CP v C) as (CC1 & CC2 & CC3).
    pose proof (bx_W v C) as (CW1 & CW2 & CW3). pose proof (bx_ZP v C) as (CZ1 & CZ2 & CZ3).
    pose proof (bx_am v C) as (Am_C & Am_F & Am_N & Am_Z & Am_S & Am_P & Am_W & _).
    pose proof (fa_of_bounds (bc_sp v)) as (Fa1 & Fa2). pose proof (bx_d_fN v C) as DfN.
    unfold IB_SAVE, IB_NFR in *.
    assert (S47 : S + 7176 <= 2 ^ 47) by (clear - Am_S; unfold amem_rng, SHB, HIGHMEM_LO in Am_S; lia).
    assert (W47 : W + WN <= 2 ^ 47) by (clear - Am_W CW1; unfold amem_rng, SHB, HIGHMEM_LO in Am_W; lia).
    assert (Z47 : bc_ZP v + 112 <= 2 ^ 47) by (clear - Am_Z; unfold amem_rng, SHB, HIGHMEM_LO in Am_Z; lia).
    assert (AmF : amem_rng FA 472) by (clear - Am_F Fa1 Fa2; unfold amem_rng in *; lia).
    assert (DSF : S + 7176 <= FA \/ FA + 472 <= S)
      by (assert (P : forall x, S <= x < S + 7176 -> ~ (FA <= x < FA + (bc_sp v - FA)))
            by (intros x Hx; pose proof (proj1 (proj2 (bx_d_sS v C x Hx))) as H; lia);
          pose proof (ptw_iv S 7176 FA (bc_sp v - FA) ltac:(lia) ltac:(lia) P); lia).
    assert (DNS : NF + 40 <= S \/ S + 7176 <= NF + 32)
      by (assert (P : forall x, S <= x < S + 7176 -> ~ (NF <= x < NF + 64))
            by (intros x Hx; exact (proj2 (proj2 (bx_d_sS v C x Hx))));
          pose proof (ptw_iv S 7176 NF 64 ltac:(lia) ltac:(lia) P); lia).
    pose proof HF as (F2 & F8 & F9 & F23 & F25 & F3 & F4).
    pose proof HV as (V27 & V18 & V21).
    pose proof (bm_fr _ _ _ _ HM) as Hfr.
    pose proof (bm_sh _ _ _ _ HM) as (_ & _ & ZS & _).
    assert (E15 : Z.land op 15 = op - 16).
    { change 15 with (Z.ones 4). rewrite Z.land_ones by lia.
      replace op with ((op - 16) + 1 * 2 ^ 4) at 1 by (cbn; lia).
      rewrite Z.mod_add by lia. apply Z.mod_small. cbn. lia. }
    rewrite <- E15 in Hl258.
    destruct (lx_entry M R FA S (bc_ZP v) (W + ir_put (w_r (b_w b))) op (ir_bits (w_r (b_w b))) RNG F9 G10 V18 F25
                ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) H32 H64 Hb DSF AmF Am_S ZS
                ltac:(fsl Hfr) C296 ltac:(fsl Hfr) ltac:(fsl Hfr) ltac:(fsl Hfr)
                ltac:(intros x Hx; apply (bm_map_S _ _ _ _ HM); lia)
                ltac:(intros x Hx; apply (bm_map_f _ _ _ _ HM); lia)
                (fp_frame472 v RNG FP C) (fp_S v RNG FP) (fp_shS v RNG FP C))
      as (R1 & MS1 & R1_22 & R1_12 & R1_26 & R1_19 & R1_24 & R1_13 & R1_10 & FR1).
    unfold lx_mem, lx_target in MS1.
    assert (Hwx_e : is_extra (w_s (lxw op (b_w b))) = Z.land op 15) by reflexivity.
    set (ex := Z.land op 15) in *.
    assert (Hex : 0 <= ex <= 5) by lia.
    assert (Px : 1 <= 2 ^ ex) by (change 1 with (2 ^ 0); apply Z.pow_le_mono_r; lia).
    assert (B116 : 0 <= (S + 116) / 2 ^ 3 < 2 ^ 57) by (split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]).
    set (Mx := wbytes (wbytes M (zw (S + 116)) (Z_to_le_bytes 4 ex)) (zw (FA + 344))
                      (Z_to_le_bytes 8 ((S + 116) / 2 ^ 3 + 2147450880))) in *.
    assert (HMx : IBMEM v (bset_w b (lxw op (b_w b))) I0 Mx).
    { subst Mx. apply (ibmem_f344 v C).
      exact (ibmem_extst v C b (lxw op (b_w b)) I0 M ex HM eq_refl eq_refl eq_refl eq_refl eq_refl). }
    assert (MFx : ib_mframe v M Mx) by (subst Mx; mfc).
    assert (AOx : agree_out [(S + 108, 4); (S + 116, 4); (FA + 344, 8); (NF + 32, 8)] M Mx)
      by (subst Mx; agw; agw; apply agree_out_refl).
    assert (Clx : cell s6a_segs Mx (S + 108) 4 (is_length (w_s (b_w b)))) by (subst Mx; cthru).
    assert (C100x : cell s6a_segs Mx (S + 116) 4 ex) by (subst Mx; cthru).
    assert (C344x : cell s6a_segs Mx (FA + 344) 8 ((S + 116) / 2 ^ 3 + 2147450880))
      by (subst Mx; apply cell_write_same; lia).
    assert (C296x : cell s6a_segs Mx (FA + 296) 8 (W + ir_put (w_r (b_w b)))) by (subst Mx; cthru).
    assert (C392x : cell s6a_segs Mx (FA + 392) 8 (ir_left (w_r (b_w b)))) by (subst Mx; cthru).
    assert (HF1 : IBFIX v R1) by (unfold IBFIX; keepr; repeat split; assumption).
    assert (HFL1 : IBFIXL v R1) by exact (IBFIX_L v R1 HF1).
    assert (HV1 : IBVARS3S (lxw op (b_w b)) R1) by (unfold IBVARS3S; cbn [lxw wset_s w_r]; keepr; exact HV).
    assert (G20' : getr R1 20 = zw ((S + 108) / 2 ^ 3 + 2147450880)) by (keepr; exact G20).
    assert (HL16 : 0 <= is_length (w_s (b_w b)) < 2 ^ 16) by lia.
    destruct (Z.eq_dec ex 0) as [X0|XN].
    - (* extra = 0: on to the distance code *)
      left. rewrite (proj2 (Z.eqb_eq ex 0) X0) in MS1. cbv iota in MS1.
      exists (lxw op (b_w b)), R1, Mx.
      split; [apply bx_zero; rewrite Hwx_e; exact X0|]. split; [exact MS1|].
      unfold lxA_post.
      split; [exact MFx|]. split; [exact HMx|]. split; [exact HF1|]. split; [exact HV1|].
      split; [exact R1_26|]. split; [exact R1_24|]. split; [exact R1_19|]. split; [exact G20'|].
      split; [exact AOx|]. split; [exact Clx|]. split; [exact C344x|]. split; [exact C296x|]. split; [exact C392x|].
      do 10 (split; [reflexivity|]).
      split; [cbn [lxw wset_s w_s iset_extra is_length]; rewrite X0 in Hl258; cbn in Hl258; lia|].
      split; [exact Hh|]. split; [exact Hb | exact Hin].
    - rewrite (proj2 (Z.eqb_neq ex 0) XN) in MS1. cbv iota in MS1.
      pose proof (bm_fr _ _ _ _ HMx) as Hfrx.
      pose proof (bm_sh _ _ _ _ HMx) as (_ & _ & ZSx & _).
      assert (W92x : forall x : word, S + 108 <= bv_unsigned x < S + 112 -> Mx x <> None)
        by (intros x Hx; apply (bm_map_S _ _ _ _ HMx); lia).
      destruct (Z_le_gt_dec ex (ir_bits (w_r (b_w b)))) as [XB|XL].
      + (* enough bits: the add *)
        left. rewrite (proj2 (Z.leb_le ex (ir_bits (w_r (b_w b)))) XB) in MS1. cbv iota in MS1.
        assert (H64h : 0 <= ir_hold (w_r (b_w b)) < 2 ^ 64)
          by (assert (2 ^ ir_bits (w_r (b_w b)) <= 2 ^ 64) by (apply Z.pow_le_mono_r; lia); lia).
        destruct (lx_add Mx R1 FA S ex (ir_hold (w_r (b_w b))) (ir_bits (w_r (b_w b))) (is_length (w_s (b_w b))) RNG
                    ltac:(keepr; exact F9) R1_10 ltac:(keepr; exact V27) ltac:(keepr; exact V18) G20'
                    ltac:(lia) ltac:(lia) ltac:(lia) H64h ltac:(lia) HL16 DSF AmF Am_S ZSx ltac:(fsl Hfrx) Clx W92x
                    (fp_frame472 v RNG FP C) (fp_S v RNG FP) (fp_shS v RNG FP C))
          as (R2 & MS2 & R2_27 & R2_18 & FR2).
        assert (NB : NEEDBITS ex (lxw op (b_w b)) = ARun tt (lxw op (b_w b))) by (apply needbits_k_done; exact XB).
        pose proof (BITSv_bound (ir_hold (w_r (b_w b))) ex ltac:(lia)) as Bi.
        exists (bx_post addL ex (lxw op (b_w b))), R2,
          (wbytes Mx (zw (S + 108)) (Z_to_le_bytes 4 (is_length (w_s (b_w b)) + BITSv (ir_hold (w_r (b_w b))) ex))).
        split; [rewrite (bx_run addL (lxw op (b_w b)) (lxw op (b_w b)) ltac:(rewrite Hwx_e; lia)
                           ltac:(rewrite Hwx_e; exact NB)); rewrite Hwx_e; reflexivity|].
        split; [exact (mstepsF_trans s6a_segs RNG _ _ _ MS1 MS2)|].
        unfold lxA_post.
        split; [apply (ib_mframe_trans v M Mx); [exact MFx|]; apply ib_mframe_w; rewrite ?length_Z_to_le_bytes;
                cbn [Z.of_nat Pos.of_succ_nat Pos.succ]; [lia | lia | intros ? ?; lia]|].
        split; [exact (ibmem_lenst v C (bset_w b (lxw op (b_w b))) (bx_post addL ex (lxw op (b_w b))) I0 Mx
                 (is_length (w_s (b_w b)) + BITSv (ir_hold (w_r (b_w b))) ex) HMx eq_refl eq_refl eq_refl eq_refl
                 eq_refl)|].
        split; [unfold IBFIX; keepr; repeat split; assumption|].
        split.
        { unfold IBVARS3S. cbn [bx_post lsym_drop lxw wset_r wset_s w_r irset_bits irset_hold
            ir_hold ir_bits ir_have].
          rewrite Z.shiftr_div_pow2 by lia. rewrite wrap32_id by lia.
          split; [exact R2_27|]. split; [exact R2_18|]. keepr. exact V21. }
        split; [keepr; exact R1_26|]. split; [keepr; exact R1_24|]. split; [keepr; exact R1_19|].
        split; [keepr; exact G20|].
        split; [agw; exact AOx|].
        split; [apply cell_write_same; lia|].
        split; [apply cell_write_other; [exact C344x | ..]; rewrite ?length_Z_to_le_bytes; lia|].
        split; [apply cell_write_other; [exact C296x | ..]; rewrite ?length_Z_to_le_bytes; lia|].
        split; [apply cell_write_other; [exact C392x | ..]; rewrite ?length_Z_to_le_bytes; lia|].
        do 10 (split; [reflexivity|]).
        split; [cbn [bx_post lsym_drop addL lxw wset_r wset_s w_s w_r iset_extra iset_length is_length]; lia|].
        cbn [bx_post lsym_drop lxw wset_r wset_s w_r w_c irset_bits irset_hold ir_hold ir_bits ir_have ir_next].
        rewrite Z.shiftr_div_pow2 by lia. rewrite wrap32_id by lia.
        split; [exact (IbA_LenSym5p.drop_lt _ _ _ Hh (conj (proj1 Hex) XB))|]. split; [lia | exact Hin].
      + (* bits < extra: the loop *)
        rewrite (proj2 (Z.leb_gt ex (ir_bits (w_r (b_w b)))) ltac:(lia)) in MS1. cbv iota in MS1.
        pose proof (lx_loop v C RNG FP 8 (bset_w b (lxw op (b_w b))) I0 R1 Mx ex HMx HFL1 HV1 R1_26 R1_19 R1_13 C100x
                      ltac:(lia) ltac:(cbn [b_w bset_w lxw wset_s w_r]; lia) Hh Hin
                      ltac:(cbn [b_w bset_w lxw wset_s w_r Z.of_nat Pos.of_succ_nat Pos.succ]; lia)) as L.
        change (b_w (bset_w b (lxw op (b_w b)))) with (lxw op (b_w b)) in L.
        destruct (NEEDBITS_k 8 ex (lxw op (b_w b))) as [[] w1 | w1 | rc w1] eqn:NB; [| | contradiction].
        2:{ (* in() at the loop *)
          right. destruct L as (R2 & M2 & MS2 & MF2 & AO2 & HM2 & FR2 & Hz2 & El2 & Q10 & Q11 & Q1).
          assert (C400' : cell s6a_segs M2 (FA + 392) 8 (ir_left (w_r w1))).
          { rewrite El2.
            eapply cell_agree_out; [exact AO2 | intros ? ? ?; cbn [in_franges] in *; lia | lia | lia | exact C392x]. }
          assert (C344' : cell s6a_segs M2 (FA + 344) 8 ((S + 116) / 2 ^ 3 + 2147450880))
            by (eapply cell_agree_out; [exact AO2 | intros ? ? ?; cbn [in_franges] in *; lia | lia | lia | exact C344x]).
          assert (HF2 : IBFIX v R2) by (unfold IBFIX; rewrite !FR2 by reflexivity; exact HF1).
          destruct (lx_null_leave b w1 I0 R2 M2 M HM2 HF2 Hz2 C400' C344' Q10 Q11 Q1 Hn Hz
                      (ib_mframe_trans v M Mx M2 MFx MF2))
            as (R3 & M3 & MS3 & LP).
          exists w1, R3, M3.
          split; [apply bx_leave; [rewrite Hwx_e; lia | rewrite Hwx_e; exact NB]|].
          split; [exact (mstepsF_trans s6a_segs RNG _ _ _ MS1 (mstepsF_trans s6a_segs RNG _ _ _ MS2 MS3))|].
          exact LP. }
        left.
        destruct L as (R2 & M2 & MS2 & MF2 & AO2 & HM2 & HV2 & Q10 & FR2 & Es & Ec & Ep & El & Hh2 & Hb2 & Hin2).
        pose proof HV2 as (W27 & W18 & W21).
        pose proof (bm_fr _ _ _ _ HM2) as Hfr2. pose proof (bm_sh _ _ _ _ HM2) as (_ & _ & ZS2 & _).
        assert (H64h : 0 <= ir_hold (w_r w1) < 2 ^ 64)
          by (assert (2 ^ ir_bits (w_r w1) <= 2 ^ 64) by (apply Z.pow_le_mono_r; lia); lia).
        assert (AOc : forall a n vv, cell s6a_segs Mx a n vv -> 0 <= a -> a + Z.of_nat n <= 2 ^ 64 ->
                      (a + Z.of_nat n <= NF + 32 \/ NF + 40 <= a) -> cell s6a_segs M2 a n vv)
          by (intros a n vv Hc H1 H2 H3; eapply cell_agree_out;
              [exact AO2 | intros ? ? ?; cbn [in_franges] in *; lia | lia | lia | exact Hc]).
        assert (Cl2 : cell s6a_segs M2 (S + 108) 4 (is_length (w_s (b_w b)))) by (apply AOc; [exact Clx | lia | zl | lia]).
        destruct (lx_add M2 R2 FA S ex (ir_hold (w_r w1)) (ir_bits (w_r w1)) (is_length (w_s (b_w b))) RNG
                    ltac:(keepr; exact F9) Q10 W27 W18 ltac:(keepr; exact G20) ltac:(lia) ltac:(lia) ltac:(lia) H64h
                    ltac:(lia) HL16 DSF AmF Am_S ZS2 ltac:(fsl Hfr2) Cl2
                    ltac:(intros x Hx; apply (bm_map_S _ _ _ _ HM2); lia)
                    (fp_frame472 v RNG FP C) (fp_S v RNG FP) (fp_shS v RNG FP C))
          as (R3 & MS3 & R3_27 & R3_18 & FR3).
        pose proof (BITSv_bound (ir_hold (w_r w1)) ex ltac:(lia)) as Bi.
        assert (Ew1s : w_s w1 = w_s (lxw op (b_w b))) by exact Es.
        exists (bx_post addL ex w1), R3,
          (wbytes M2 (zw (S + 108)) (Z_to_le_bytes 4 (is_length (w_s (b_w b)) + BITSv (ir_hold (w_r w1)) ex))).
        split; [rewrite (bx_run addL (lxw op (b_w b)) w1 ltac:(rewrite Hwx_e; lia)
                           ltac:(rewrite Hwx_e; exact NB)); rewrite Hwx_e; reflexivity|].
        split; [exact (mstepsF_trans s6a_segs RNG _ _ _ MS1 (mstepsF_trans s6a_segs RNG _ _ _ MS2 MS3))|].
        unfold lxA_post.
        split; [apply (ib_mframe_trans v M Mx); [exact MFx|]; apply (ib_mframe_trans v Mx M2); [exact MF2|];
                apply ib_mframe_w; rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ];
                [lia | lia | intros ? ?; lia]|].
        split.
        { apply (ibmem_lenst v C (bset_w b w1) _ I0 M2 _ HM2); [| reflexivity .. ].
          cbn [bx_post lsym_drop addL wset_r wset_s w_s b_w bset_w]. rewrite Ew1s. reflexivity. }
        split; [unfold IBFIX; keepr; repeat split; assumption|].
        split.
        { unfold IBVARS3S. cbn [bx_post lsym_drop wset_r wset_s w_r irset_bits irset_hold
            ir_hold ir_bits ir_have].
          rewrite Z.shiftr_div_pow2 by lia. rewrite wrap32_id by lia.
          split; [exact R3_27|]. split; [exact R3_18|]. keepr. exact W21. }
        split; [keepr; exact R1_26|]. split; [keepr; exact R1_24|]. split; [keepr; exact R1_19|].
        split; [keepr; exact G20|].
        split; [agw; intros y Hy; cbn [in_franges] in Hy; rewrite (AO2 y ltac:(cbn [in_franges]; lia));
                apply AOx; cbn [in_franges]; lia|].
        cbn [bx_post lsym_drop addL wset_r wset_s w_s w_c w_r irset_bits irset_hold ir_put ir_left
             iset_length is_length is_mode is_wsize is_whave is_window is_distcode is_distbits is_codes].
        rewrite Ew1s. cbn [lxw wset_s w_s iset_extra is_length is_mode is_wsize is_whave is_window is_distcode
                           is_distbits is_codes].
        split; [apply cell_write_same; lia|].
        split; [apply cell_write_other; [apply AOc; [exact C344x | lia | zl | zl] | ..];
                rewrite ?length_Z_to_le_bytes; lia|].
        split; [rewrite Ep; apply cell_write_other; [apply AOc; [exact C296x | lia | zl | zl] | ..];
                rewrite ?length_Z_to_le_bytes; lia|].
        split; [rewrite El; apply cell_write_other; [apply AOc; [exact C392x | lia | zl | zl] | ..];
                rewrite ?length_Z_to_le_bytes; lia|].
        split; [exact Ec|]. split; [exact Ep|]. split; [exact El|].
        do 7 (split; [reflexivity|]).
        split; [lia|].
        cbn [ir_hold ir_bits ir_have ir_next irset_bits irset_hold].
        rewrite Z.shiftr_div_pow2 by lia. rewrite wrap32_id by lia.
        split; [exact (IbA_LenSym5p.drop_lt _ _ _ Hh2 (conj (proj1 Hex) (proj1 Hb2)))|]. split; [lia | exact Hin2].
  Qed.
End Lx.
End FXG.
