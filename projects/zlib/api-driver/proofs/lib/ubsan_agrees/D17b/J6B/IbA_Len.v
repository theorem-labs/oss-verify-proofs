(* E24b, IbA_Len (          ): LEN's slow arm (infback.c [:478-583]), have < 6 or left < 258: the slow symbol
   (ls_sym) and what LEN does with it: a literal (room left: ll_arm_lit_room; the window to out() first:
   ll_arm_lit_flush), the end of the block (ll_arm_eob), an invalid code (ll_arm_bad), or a length (ds_all: the
   length's extra bits, the distance, its extra bits, the too-far check), then MATCH's copy loop:        's
   dcopy_arm_stmt (IbA_DistS), a Section hypothesis here. len_slow_facts lists what the slow arm needs beyond
   IBMEM / IBFIX / IBVARS; IbA_LenInv gives them from        's loop invariant and joins the fast path. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState InflateArms InfBack InflateGarbBase
  InflateInv InflateInvTab.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6U Require Import Segs6u.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require ZArmsGen.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6B Require Import IbCtx6 IbLib6 IbPull6 IbA_LenSym0 IbA_LenSym5
  IbA_LenLit2 IbA_LenLit3 IbA_Dist0 IbA_Dist13.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6B Require IbA_DistS.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.PropExec.FPState}.
Section Len.
  Variable v : ibcv.

  (** what LEN's slow arm needs beyond IBMEM / IBFIX / IBVARS and mode = LEN: the unread input's bytes, hold / bits,
      the window (its array, bytes and bounds; put + left = wsize), the code tables' offsets and tab_ok at some
      extents, in() has nothing left (              ), out()'s counters *)
  Record len_slow_facts (b : ibst) (lext dext : Z) : Prop := LSF {
    lsf_in_b : forall j, 0 <= j < ir_have (w_r (b_w b)) ->
               0 <= arr_get (ic_input (w_c (b_w b))) (ir_next (w_r (b_w b)) + j) < 256;
    lsf_hold : 0 <= ir_hold (w_r (b_w b)) < 2 ^ ir_bits (w_r (b_w b));
    lsf_bits : 0 <= ir_bits (w_r (b_w b)) < 64;
    lsf_win_len : arr_len (is_window (w_s (b_w b))) = bc_WN v;
    lsf_win_b : forall i, 0 <= i < bc_WN v -> 0 <= arr_get (is_window (w_s (b_w b))) i < 256;
    lsf_put : 0 <= ir_put (w_r (b_w b));
    lsf_left : 0 <= ir_left (w_r (b_w b));
    lsf_put_left : ir_put (w_r (b_w b)) + ir_left (w_r (b_w b)) = is_wsize (w_s (b_w b));
    lsf_wsize : 0 < is_wsize (w_s (b_w b)) <= 32768 /\ is_wsize (w_s (b_w b)) <= bc_WN v;
    lsf_whave : 0 <= is_whave (w_s (b_w b)) <= is_wsize (w_s (b_w b));
    lsf_lc : match is_lencode (w_s (b_w b)) with CDyn ofs => 0 <= ofs <= 1444 | _ => True end;
    lsf_dc : match is_distcode (w_s (b_w b)) with CDyn ofs => 0 <= ofs <= 1444 | _ => True end;
    lsf_ltab : tab_ok LENS (cat (is_codes (w_s (b_w b))) (is_lencode (w_s (b_w b)))) (is_lenbits (w_s (b_w b))) lext
               = true;
    lsf_lext : lext <= cext (is_lencode (w_s (b_w b)));
    lsf_dtab : tab_ok DISTS (cat (is_codes (w_s (b_w b))) (is_distcode (w_s (b_w b)))) (is_distbits (w_s (b_w b)))
                 dext = true;
    lsf_dext : dext <= cext (is_distcode (w_s (b_w b)));
    lsf_in_nil : snd (ZArmsGen.ib_in (b_i b)) = [];
    lsf_in_len : zlength (snd (b_i b)) < 2 ^ 31;
    lsf_out : 0 <= ZArmsGen.ibo_total (b_o b) <= DslZlib.IB_OUT_MAX /\ 0 <= ZArmsGen.ibo_calls (b_o b) < 2 ^ 62
              /\ 0 <= ZArmsGen.ibo_h (b_o b) < 2 ^ 64;
    lsf_calls : ZArmsGen.ibo_calls (b_o b) <= ZArmsGen.ibo_total (b_o b) }.

  Lemma arm_post_pre : forall {A} (r : @bres ZArmsGen.ib_inst ZArmsGen.ib_outst A) M M1 R' M' pc',
    ib_mframe v M M1 -> ib_arm_post v r M1 R' M' pc' -> ib_arm_post v r M R' M' pc'.
  Proof. intros A r M M1 R' M' pc' H1 [H2 H3]. split; [exact (ib_mframe_trans v M M1 M' H1 H2) | exact H3]. Qed.

  Lemma arm_post_bool : forall {A} (r : @bres ZArmsGen.ib_inst ZArmsGen.ib_outst A) M M1 R' M' pc',
    ib_mframe v M M1 -> ib_arm_post v r M1 R' M' pc' ->
    ib_arm_post v (match r with BOk _ _ b2 => BOk bool true b2 | BOut _ b2 => BOut bool b2 end) M R' M' pc'.
  Proof.
    intros A r M M1 R' M' pc' H1 [H2 H3]. split; [exact (ib_mframe_trans v M M1 M' H1 H2)|].
    destruct r; exact H3.
  Qed.

  Hypothesis C : ibctx v.
  (* MATCH's copy loop, from its head (f_inflateBack + 0x1078) to the dispatch or inf_leave:        's IbA_DistCopy *)
  Hypothesis DCOPY : IbA_DistS.dcopy_arm_stmt v.

  Theorem len_slow_arm : forall (b : ibst) (I0 : Z) (R : bvmap 5 word) (M : word -> option byte) (lext dext : Z),
    IBMEM v b I0 M -> IBFIX v R -> IBVARS v (b_w b) R -> is_mode (w_s (b_w b)) = LEN ->
    (ir_have (w_r (b_w b)) < 6 \/ ir_left (w_r (b_w b)) < 258) -> len_slow_facts b lext dext ->
    exists R' M' pc', msteps s6u_segs (mkst R (zw (pcb_arm LEN)) M s6u_rom) (mkst R' (zw pc') M' s6u_rom)
      /\ ib_arm_post v (back_step ZArmsGen.ib_in ZArmsGen.ib_out b) M R' M' pc'.
  Proof.
    intros b I0 R M lext dext HM HF HV Hm Hslow LS0.
    destruct LS0 as [Lib Lh Lb Lwl Lwb Lpt Hl0 Lpl [Hws Lws] Lwh0 Llc Ldc LT LX DT DX Hn Hz Hout Hcl].
    assert (Lwh : 0 <= is_whave (w_s (b_w b)) < 2 ^ 31) by lia.
    assert (Hl31 : 0 <= ir_left (w_r (b_w b)) < 2 ^ 31) by lia.
    rewrite (back_step_len_slow b Hm Hslow).
    pose proof (ls_sym v C b I0 R M lext HM HF HV Hm Hslow LT LX Llc Lh Lb Hl31 Lib Hn Hz) as LS.
    revert LS. destruct (back_lsym_am (b_w b)) as [here w1 | w1 | rc w1] eqn:EA; intros LS.
    2:{ (* in() has nothing left: inf_leave *)
      rewrite (lift_ex_leave back_lsym_am b w1 Hn EA).
      destruct LS as (R1 & M1 & MS1 & MF1 & HM1 & HF1 & HV1 & G23 & G18).
      exists R1, M1, pcb_leave. split; [exact MS1|]. split; [exact MF1|].
      split; [reflexivity|]. split; [exists 0; exact HM1|]. split; [exact HF1|]. split; [exact HV1|].
      split; [exact G23 | exact G18]. }
    2:{ destruct LS. }
    destruct LS as (R1 & M1 & MS1 & MF1 & HM1 & HF1 & HV1 & G12 & G13 & Clen & Ews & Ewc & Ep & El & Hh1 & Hb1 & Hi1
                    & Hlk & Ht).
    rewrite (lift_run back_lsym_am b here w1 EA). cbv beta iota.
    assert (S1m : is_mode (w_s w1) = LEN) by (rewrite Ews; exact Hm).
    assert (S1len : is_length (w_s w1) = code_val here) by (rewrite Ews; reflexivity).
    assert (S1ws : is_wsize (w_s w1) = is_wsize (w_s (b_w b))) by (rewrite Ews; reflexivity).
    assert (S1wh : is_whave (w_s w1) = is_whave (w_s (b_w b))) by (rewrite Ews; reflexivity).
    assert (S1win : is_window (w_s w1) = is_window (w_s (b_w b))) by (rewrite Ews; reflexivity).
    pose proof (term_ok_LENS 15 here Ht) as (Tb & Tc).
    destruct Hout as (Ho1 & Ho2 & Ho3).
    destruct (Z.eq_dec (code_op here) 0) as [H0|H0].
    - (* a literal *)
      assert (Hval : code_val here < 256).
      { destruct Tc as [(T1 & T2) | [(T1 & T2 & T3 & T4) | (T1 & T2)]]; [exact T2 | lia |].
        exfalso. rewrite H0 in T1. apply T1. reflexivity. }
      destruct (Z.eq_dec (ir_left (w_r (b_w b))) 0) as [L0|L0].
      + destruct (ll_arm_lit_flush v C (bset_w b w1) I0 R1 M1 here HM1 HF1 HV1 G12 G13 S1m S1len H0 Hval Clen
                    ltac:(cbn [b_w bset_w]; rewrite El; exact L0)
                    ltac:(cbn [b_w bset_w]; rewrite S1ws; lia)
                    ltac:(cbn [b_w bset_w]; rewrite S1ws; exact Lws)
                    ltac:(cbn [b_w bset_w]; rewrite S1ws, S1win, Lwl; exact Lws)
                    ltac:(intros j Hj; cbn [b_w bset_w] in Hj |- *; rewrite S1win; rewrite S1ws in Hj; apply Lwb; lia)
                    Ho1 Ho2 Ho3)
          as (R2 & M2 & pc2 & MS2 & P2).
        exists R2, M2, pc2. split; [exact (msteps_trans s6u_segs _ _ _ MS1 MS2)|].
        exact (arm_post_pre _ M M1 R2 M2 pc2 MF1 P2).
      + destruct (ll_arm_lit_room v C (bset_w b w1) I0 R1 M1 here HM1 HF1 HV1 G12 G13 S1m S1len H0 Hval
                    ltac:(cbn [b_w bset_w]; rewrite Ep; exact Lpt)
                    ltac:(cbn [b_w bset_w]; rewrite El; lia)
                    ltac:(cbn [b_w bset_w]; rewrite Ep, El; lia)
                    ltac:(cbn [b_w bset_w]; rewrite Ep, El, S1win, Lwl; lia))
          as (R2 & M2 & pc2 & MS2 & P2).
        exists R2, M2, pc2. split; [exact (msteps_trans s6u_segs _ _ _ MS1 MS2)|].
        exact (arm_post_pre _ M M1 R2 M2 pc2 MF1 P2).
    - destruct (Z.eq_dec (Z.land (code_op here) 32) 0) as [H32|H32].
      2:{ (* the end of the block *)
        destruct (ll_arm_eob v C (bset_w b w1) I0 R1 M1 here HM1 HF1 HV1 G13 H0 H32) as (R2 & M2 & pc2 & MS2 & P2).
        exists R2, M2, pc2. split; [exact (msteps_trans s6u_segs _ _ _ MS1 MS2)|].
        exact (arm_post_pre _ M M1 R2 M2 pc2 MF1 P2). }
      destruct (Z.eq_dec (Z.land (code_op here) 64) 0) as [H64|H64].
      2:{ (* an invalid code *)
        destruct (ll_arm_bad v C (bset_w b w1) I0 R1 M1 here HM1 HF1 HV1 G13 H0 H32 H64) as (R2 & M2 & pc2 & MS2 & P2).
        exists R2, M2, pc2. split; [exact (msteps_trans s6u_segs _ _ _ MS1 MS2)|].
        exact (arm_post_pre _ M M1 R2 M2 pc2 MF1 P2). }
      (* a length: the distance part, then the copy loop *)
      assert (Hop : 16 <= code_op here <= 21 /\ 3 <= code_val here /\ code_val here + 2 ^ (code_op here - 16) - 1 <= 258).
      { destruct Tc as [(T1 & T2) | [(T1 & T2 & T3 & T4) | (T1 & T2)]]; [lia | | contradiction].
        rewrite Z.shiftl_1_l in T3. lia. }
      destruct Hop as (Hop & Hv3 & Hv258).
      rewrite (len_k_dist (bset_w b w1) here H0 H32 H64).
      generalize (ds_all v C (bset_w b w1) I0 R1 M1 dext (code_op here) HM1 HF1 HV1 G13 S1m Hop H32 H64
                    ltac:(cbn [b_w bset_w]; rewrite S1len; exact Hv3)
                    ltac:(cbn [b_w bset_w]; rewrite S1len; exact Hv258)
                    ltac:(cbn [b_w bset_w]; rewrite Ews; exact DT)
                    ltac:(cbn [b_w bset_w]; rewrite Ews; exact DX)
                    ltac:(cbn [b_w bset_w]; rewrite Ews; exact Ldc)
                    Hh1 Hb1 Hi1 Hn Hz
                    ltac:(cbn [b_w bset_w]; rewrite S1len; exact Clen)
                    ltac:(cbn [b_w bset_w]; rewrite S1ws; lia)
                    ltac:(cbn [b_w bset_w]; rewrite S1wh; lia)
                    ltac:(cbn [b_w bset_w]; rewrite El, S1ws; lia)).
      destruct (lift ZArmsGen.ib_in (back_dist_am (code_op here)) (bset_w b w1)) as [[|] b2 | b2]; intros DS.
      + (* the distance is good: the copy loop *)
        destruct DS as (R2 & M2 & MS2 & DP). unfold dc_pre in DP.
        destruct DP as (MF2 & HM2 & HF2 & HV2 & Cl2 & Co2 & Ei2 & Eo2 & Ep2 & El2 & Em2 & Ews2 & Ewh2 & Ewin2 & Hlen2
                        & Hoff2 & Hfar2 & Hh2 & Hb2 & Hin2).
        cbn [b_w b_i b_o bset_w] in Ei2, Eo2, Ep2, El2, Em2, Ews2, Ewh2, Ewin2.
        assert (P : IbA_DistS.dc_pre v b2 I0 R2 M2).
        { constructor; try assumption.
          - rewrite Em2. exact S1m.
          - constructor; try assumption.
            + rewrite Ewin2, S1win. exact Lwl.
            + rewrite Ewin2, S1win. exact Lwb.
            + rewrite Ep2, Ep. exact Lpt.
            + rewrite El2, El. exact Hl0.
            + rewrite Ep2, El2, Ews2, Ep, El, S1ws. exact Lpl.
            + rewrite Ews2, S1ws. split; [exact Hws | exact Lws].
            + rewrite Ewh2, Ews2, S1wh, S1ws. lia.
            + rewrite Ei2. exact Hn.
            + rewrite Ei2. exact Hz.
            + rewrite Eo2. exact (conj Ho1 (conj Ho2 Ho3)).
            + rewrite Eo2. exact Hcl. }
        destruct (DCOPY b2 I0 R2 M2 P) as (R3 & M3 & pc3 & MS3 & P3).
        assert (Ed : IbA_DistS.dcopy_k = dist_copy) by reflexivity. rewrite Ed in P3.
        exists R3, M3, pc3.
        split; [exact (msteps_trans s6u_segs _ _ _ MS1 (msteps_trans s6u_segs _ _ _ MS2 MS3))|].
        exact (arm_post_bool (dist_copy b2) M M2 R3 M3 pc3 (ib_mframe_trans v M M1 M2 MF1 MF2) P3).
      + (* an invalid distance code, or one too far back: the dispatch at BAD *)
        destruct DS as (R2 & M2 & MS2 & MF2 & HM2 & HF2 & HV2 & G2).
        exists R2, M2, pcb_disp. split; [exact (msteps_trans s6u_segs _ _ _ MS1 MS2)|].
        split; [exact (ib_mframe_trans v M M1 M2 MF1 MF2)|].
        split; [reflexivity|]. split; [exact HM2|]. split; [exact HF2|]. split; [exact HV2 | exact G2].
      + (* in() has nothing left: inf_leave *)
        destruct DS as (R2 & M2 & MS2 & MF2 & HM2 & HF2 & HV2 & G23 & G18).
        exists R2, M2, pcb_leave. split; [exact (msteps_trans s6u_segs _ _ _ MS1 MS2)|].
        split; [exact (ib_mframe_trans v M M1 M2 MF1 MF2)|].
        split; [reflexivity|]. split; [exists 0; exact HM2|]. split; [exact HF2|]. split; [exact HV2|].
        split; [exact G23 | exact G18].
  Qed.
End Len.
End FXG.
