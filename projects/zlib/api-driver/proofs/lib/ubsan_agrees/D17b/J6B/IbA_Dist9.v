(* E24b, IbA_Dist9 (          ): the distance symbol, whole: from the distance code's setup (dd_S), the model's
   dist_rest up to its tail against the machine. A symbol ends at dd_T with the tail still to run (here, and the
   state after DROPBITS); a dry input ends at inf_leave, in() having nothing left. *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.J6S Require Import InflMem.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6U Require Import InflRod6.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require ZArmsGen.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6B Require Import IbCtx6 IbLib6 IbPull6 IbMem6 IbIn6 IbA_LenSym0 IbA_LenSym2
  IbA_LenTab IbA_LenSym5 IbA_Dist0 IbA_Dist1 IbA_Dist2 IbA_Dist3 IbA_Dist7 IbA_Dist8.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Lemma land240_small : forall op, 0 <= op < 16 -> Z.land op 240 = 0.
Proof.
  intros op H.
  assert (Hc : op = 0 \/ op = 1 \/ op = 2 \/ op = 3 \/ op = 4 \/ op = 5 \/ op = 6 \/ op = 7 \/ op = 8 \/ op = 9
               \/ op = 10 \/ op = 11 \/ op = 12 \/ op = 13 \/ op = 14 \/ op = 15) by lia.
  repeat (destruct Hc as [E|Hc]; [rewrite E; reflexivity|]). rewrite Hc. reflexivity.
Qed.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.PropExec.FPState}.
Section Dec.
  Variable v : ibcv.
  Hypothesis C : ibctx v.

  (* the leave's post, as LEN's arm needs it *)
  Definition ds_leave_post (b : ibst) (w1 : iw) (M : word -> option byte) (R1 : bvmap 5 word)
             (M1 : word -> option byte) : Prop :=
    ib_mframe v M M1 /\ IBMEM v (mkB (set_ret (null_in w1) Z_BUF_ERROR) (b_i b) (b_o b)) 0 M1 /\ IBFIX v R1
    /\ IBVARSL v (set_ret (null_in w1) Z_BUF_ERROR) R1
    /\ getr R1 26 = zw (ir_ret (w_r (set_ret (null_in w1) Z_BUF_ERROR)))
    /\ getr R1 18 = zw (if ir_ret (w_r (set_ret (null_in w1) Z_BUF_ERROR)) =? Z_STREAM_END then 1 else 0).

  (* at dd_T: the state after DROPBITS(here.bits), here's op and op & 64 in registers *)
  Definition ds_tail_pre (b : ibst) (I0 : Z) (h : Z) (w3 : iw) (M : word -> option byte) (R1 : bvmap 5 word)
             (M1 : word -> option byte) : Prop :=
    ib_mframe v M M1 /\ IBMEM v (bset_w b w3) I0 M1 /\ IBFIX v R1 /\ IBVARS v w3 R1
    /\ getr R1 14 = zw (code_op h) /\ getr R1 11 = zw (Z.land (code_op h) 64) /\ getr R1 12 = zw h
    /\ w_s w3 = w_s (b_w b) /\ w_c w3 = w_c (b_w b)
    /\ ir_put (w_r w3) = ir_put (w_r (b_w b)) /\ ir_left (w_r w3) = ir_left (w_r (b_w b))
    /\ 0 <= ir_hold (w_r w3) < 2 ^ ir_bits (w_r w3) /\ 0 <= ir_bits (w_r w3) < 64
    /\ (forall j, 0 <= j < ir_have (w_r w3) -> 0 <= arr_get (ic_input (w_c w3)) (ir_next (w_r w3) + j) < 256)
    /\ is_linkop (code_op h) = false /\ term_ok DISTS 15 h = true /\ 0 <= h < 2 ^ 32
    /\ cell s6u_segs M1 (bc_S v + 108) 4 (is_length (w_s w3)).

  Lemma ds_dec : forall (b : ibst) (I0 : Z) (R : bvmap 5 word) (M : word -> option byte) (ext : Z),
    IBMEM v b I0 M -> IBFIX v R -> IBVARS v (b_w b) R -> is_mode (w_s (b_w b)) = LEN ->
    tab_ok DISTS (cat (is_codes (w_s (b_w b))) (is_distcode (w_s (b_w b)))) (is_distbits (w_s (b_w b))) ext = true ->
    ext <= cext (is_distcode (w_s (b_w b))) -> ib_cofs (is_distcode (w_s (b_w b))) ->
    0 <= ir_hold (w_r (b_w b)) < 2 ^ ir_bits (w_r (b_w b)) -> 0 <= ir_bits (w_r (b_w b)) < 64 ->
    (forall j, 0 <= j < ir_have (w_r (b_w b)) ->
               0 <= arr_get (ic_input (w_c (b_w b))) (ir_next (w_r (b_w b)) + j) < 256) ->
    snd (ZArmsGen.ib_in (b_i b)) = [] -> zlength (snd (b_i b)) < 2 ^ 31 ->
    cell s6u_segs M (bc_S v + 108) 4 (is_length (w_s (b_w b))) ->
    (exists w1 R1 M1, dist_rest (b_w b) = ALeave w1
       /\ msteps s6u_segs (mkst R (zw dd_S) M s6u_rom) (mkst R1 (zw pcb_leave) M1 s6u_rom)
       /\ ds_leave_post b w1 M R1 M1)
    \/ (exists h w3 R1 M1, dist_rest (b_w b) = dist_tail h w3
       /\ msteps s6u_segs (mkst R (zw dd_S) M s6u_rom) (mkst R1 (zw dd_T) M1 s6u_rom)
       /\ ds_tail_pre b I0 h w3 M R1 M1).
  Proof.
    intros b I0 R M ext HM HF HV Hm T Hext Hcofs Hh Hb Hin Hn Hz Clen.
    pose proof C as C'.
    destruct C' as [Cret Csp CZ CS CC CW DfZ DfS DfC DfW DZS DZC DZW DSC DSW DCW CI DIf DIZ DIS DIC DIW OZ OC OS OW
                    NI DNf DNZ DNS DNC DNW Sb].
    destruct Csp as (Csp1 & Csp2 & Csp3 & Csp4). destruct CS as (CS1 & CS2 & CS3).
    destruct CI as (CI1 & CI2 & CI3). destruct NI as (NI1 & NI2 & NI3 & NI4).
    clear Cret DfZ DfC DfW DZS DZC DZW DSC DSW DCW DIZ DIS DIC DIW OZ OC OS OW DNZ DNS DNC DNW CZ CW CC Sb DIf DNf.
    pose proof HM as HM'.
    destruct HM' as [Mrod _ _ _ _ _ _ _ _ (Hv0 & Hv1) _ _ _ Mtab Mfr _ _ MmS _ _ Marr].
    destruct (Mtab Hm) as (_ & T112 & _ & T124 & _).
    destruct Mfr as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & F56 & _ & _ & _ & _).
    pose proof HF as (F2 & F26 & F21 & F9 & F3 & F4). pose proof HV as (V8 & V24 & V10 & V27 & V19).
    destruct (ib_tab_cells v C _ M _ Mrod Marr Hcofs) as (TAB & TABr & TA0 & TAn).
    unfold IB_FRAME in *.
    pose proof (tab1_facts DISTS _ _ ext (ir_hold (w_r (b_w b))) T ltac:(lia)) as (_ & Rdb & _ & _).
    (* the setup *)
    destruct (dd_setup M R (bc_sp v - 256) (bc_S v) (ir_bits (w_r (b_w b))) (is_distbits (w_s (b_w b))) F2 V24
                ltac:(lia) ltac:(rewrite Zminus_mod, Csp3; reflexivity) CS1 CS2 CS3 Hb ltac:(lia) F56 T124)
      as (R0 & MS0 & R0_12 & R0_18 & FR0).
    assert (HF0 : IBFIX v R0) by (unfold IBFIX; rewrite !FR0 by reflexivity; exact HF).
    assert (HV0 : IBVARS v (b_w b) R0) by (unfold IBVARS; cbv zeta; rewrite !FR0 by reflexivity; exact HV).
    (* the first level *)
    pose proof (dd_loop1 v C 8 b I0 R0 M ext HM HF0 HV0 R0_18 R0_12 Hm T Hext Hcofs Hh Hb Hin ltac:(cbn; lia)) as L1.
    change (DECODE_k 8 (is_distcode (w_s (b_w b))) (fun h => BITSv h (is_distbits (w_s (b_w b)))) code_bits (b_w b))
      with (DECODE1 (is_distcode (w_s (b_w b))) (is_distbits (w_s (b_w b))) (b_w b)) in L1.
    destruct (DECODE1 (is_distcode (w_s (b_w b))) (is_distbits (w_s (b_w b))) (b_w b)) as [h1 w1 | w1 | rc w1] eqn:E1;
      [| | contradiction].
    2:{ (* no input at the first level *)
      left. exists w1.
      destruct L1 as (R1 & M1 & MS1 & MF1 & HM1 & HF1 & Hz1 & Q27 & Q19 & Q10 & Q11 & Q1).
      destruct (ib_in_null_at v C dd_R b w1 I0 R1 M1 dd_R_ret dd_ret1_fail HM1 HF1 Hz1 Q27 Q19 Q10 Q11 Q1 Hn Hz)
        as (R2 & M2 & MS2 & MF2 & HM2 & HF2 & HL2 & Q23 & Q18).
      exists R2, M2. split; [exact (rest_leave1 (b_w b) w1 E1)|].
      split; [exact (msteps_trans s6u_segs _ _ _ MS0 (msteps_trans s6u_segs _ _ _ MS1 MS2))|].
      split; [eapply ib_mframe_trans; [exact MF1 | exact MF2]|].
      split; [exact HM2|]. split; [exact HF2|]. split; [exact HL2|]. split; [exact Q23 | exact Q18]. }
    destruct L1 as (R1 & M1 & MS1 & MF1 & HM1 & HF1 & HV1 & Q18 & Q11 & Q12 & Q23 & Q25 & Q13 & Es & Ec & Ep & El
                    & Hh1 & Hb1 & Eh1 & Hcb1 & Hin1 & Ag1).
    pose proof HV1 as (V8' & V24' & V10' & V27' & V19'). pose proof HF1 as (F2' & F26' & F21' & F9' & F3' & F4').
    pose proof (tab1_facts DISTS _ _ ext (ir_hold (w_r w1)) T ltac:(lia)) as X1. cbv zeta in X1.
    rewrite <- Eh1 in X1. destruct X1 as (Ix1 & _ & Bcb & Cases).
    pose proof (TABr (BITSv (ir_hold (w_r w1)) (is_distbits (w_s (b_w b)))) ltac:(lia)) as Hc1. rewrite <- Eh1 in Hc1.
    assert (Hh64 : 0 <= ir_hold (w_r w1) < 2 ^ 64)
      by (assert (2 ^ ir_bits (w_r w1) <= 2 ^ 64) by (apply Z.pow_le_mono_r; lia); lia).
    pose proof (code_op_range h1) as Rop1.
    destruct (Z.eqb_spec (Z.land (code_op h1) 240) 0) as [L|L].
    - (* a link: the second level *)
      pose proof (link_op_lt16 h1 L) as L16.
      destruct Cases as [(Cop & TM) | (Op1 & Ob & SUB)].
      { exfalso. apply term_ok_DISTS in TM. destruct TM as (_ & [(O & _) | (O & _)]); [lia | exact (land64_240 _ O L)]. }
      destruct (SUB (ir_hold (w_r w1)) ltac:(lia)) as (Ix2 & _).
      destruct (dd_link M1 R1 (ib_codeptr v (is_distcode (w_s (b_w b)))) (cext (is_distcode (w_s (b_w b))))
                  (ir_hold (w_r w1)) (ir_bits (w_r w1)) h1 Q12 Q25 Q11 Q13 V8' V24' TA0 TAn Hc1 ltac:(lia) ltac:(lia)
                  Hh64 ltac:(lia) ltac:(lia))
        as (R2 & MS2 & R2_13 & R2_20 & R2_22 & R2_24 & FR2).
      assert (HF2 : IBFIX v R2) by (unfold IBFIX; rewrite !FR2 by reflexivity; exact HF1).
      assert (L2 : forall h', 0 <= h' -> 0 <= ls_idx2 h1 h' < cext (is_distcode (w_s (b_w (bset_w b w1))))
                      /\ code_bits h1 + code_bits (cat (is_codes (w_s (b_w (bset_w b w1))))
                                                       (is_distcode (w_s (b_w (bset_w b w1)))) (ls_idx2 h1 h')) <= 15).
      { intros h' Hh'. cbn [b_w bset_w]. rewrite Es. destruct (SUB h' Hh') as (J1 & _ & J3).
        pose proof (term_ok_bits _ _ _ J3). lia. }
      pose proof (dd_loop2 v C 8 (bset_w b w1) I0 R2 M1 h1 HM1 HF2 ltac:(cbn [b_w bset_w]; rewrite Es; exact Hm)
                    ltac:(cbn [b_w bset_w]; rewrite Es; exact Hcofs)
                    ltac:(rewrite FR2 by reflexivity; exact V8') ltac:(rewrite FR2 by reflexivity; exact Q18)
                    R2_24 ltac:(rewrite FR2 by reflexivity; exact V10') ltac:(rewrite FR2 by reflexivity; exact V27')
                    ltac:(rewrite FR2 by reflexivity; exact V19') R2_13
                    ltac:(rewrite FR2 by reflexivity; cbn [b_w bset_w]; rewrite Es; exact Q11)
                    ltac:(rewrite FR2 by reflexivity; exact Q25) ltac:(rewrite FR2 by reflexivity; exact Q23)
                    R2_20 R2_22 Hc1 ltac:(lia) ltac:(lia) L2 Hh1 ltac:(cbn [b_w bset_w]; lia) Hin1
                    ltac:(cbn [b_w bset_w Z.of_nat Pos.of_succ_nat Pos.succ]; lia)) as L2'.
      change (b_w (bset_w b w1)) with w1 in L2'. rewrite Es in L2'.
      change (DECODE_k 8 (is_distcode (w_s (b_w b))) (ls_idx2 h1) (fun here => wrap32 (code_bits h1 + code_bits here)) w1)
        with (DECODE2 (is_distcode (w_s (b_w b))) h1 w1) in L2'.
      destruct (DECODE2 (is_distcode (w_s (b_w b))) h1 w1) as [h2 w2 | w2 | rc w2] eqn:E2; [| | contradiction].
      2:{ (* no input at the second level *)
        left. exists w2.
        destruct L2' as (R3 & M3 & MS3 & MF3 & HM3 & HF3 & Hz3 & Q27 & Q19 & Q10 & Q11' & Q1).
        destruct (ib_in_null_at v C dd_R2 b w2 I0 R3 M3 dd_R2_ret dd_ret2_fail HM3 HF3 Hz3 Q27 Q19 Q10 Q11' Q1 Hn Hz)
          as (R4 & M4 & MS4 & MF4 & HM4 & HF4 & HL4 & Q23' & Q18').
        exists R4, M4. split; [exact (rest_leave2 (b_w b) h1 w1 w2 E1 L E2)|].
        split; [exact (msteps_trans s6u_segs _ _ _ MS0 (msteps_trans s6u_segs _ _ _ MS1
                         (msteps_trans s6u_segs _ _ _ MS2 (msteps_trans s6u_segs _ _ _ MS3 MS4))))|].
        split; [eapply ib_mframe_trans; [exact MF1 | eapply ib_mframe_trans; [exact MF3 | exact MF4]]|].
        split; [exact HM4|]. split; [exact HF4|]. split; [exact HL4|]. split; [exact Q23' | exact Q18']. }
      right.
      destruct L2' as (R3 & M3 & MS3 & MF3 & HM3 & HF3 & Q8 & Q24 & Q10 & Q27 & Q19 & Q12' & Q14' & Q11' & Es2 & Ec2
                       & Ep2 & El2 & Hh2 & Hb2 & Eh2 & Hcb2 & Hin2 & Ag2).
      rewrite Ec in Ec2. rewrite Ep in Ep2. rewrite El in El2.
      destruct (SUB (ir_hold (w_r w2)) ltac:(lia)) as (Jx & NL2 & TM2). rewrite <- Eh2 in NL2, TM2.
      pose proof (term_ok_bits _ _ _ TM2) as Bcb2.
      pose proof (TABr _ (conj (proj1 Jx) (Z.lt_le_trans _ _ _ (proj2 Jx) Hext))) as Hc2. rewrite <- Eh2 in Hc2.
      exists h2, (lsym_drop (code_bits h2) (lsym_drop (code_bits h1) w2)), R3, M3.
      split; [exact (rest_link (b_w b) h1 w1 h2 w2 E1 L E2)|].
      split; [exact (msteps_trans s6u_segs _ _ _ MS0 (msteps_trans s6u_segs _ _ _ MS1
                       (msteps_trans s6u_segs _ _ _ MS2 MS3)))|].
      split; [eapply ib_mframe_trans; [exact MF1 | exact MF3]|].
      split.
      { apply (ibmem_same v (bset_w b w2) I0 M3); [exact HM3 | ..]; cbn [b_w bset_w lsym_drop w_s w_c w_r wset_r];
          try reflexivity; repeat split; reflexivity. }
      split; [exact HF3|].
      split.
      { unfold IBVARS. cbv zeta. cbn [lsym_drop w_r wset_r irset_bits irset_hold ir_hold ir_bits ir_have ir_put ir_left].
        rewrite !Z.shiftr_div_pow2 by lia.
        rewrite (wrap32_id (ir_bits (w_r w2) - code_bits h1)) by lia.
        rewrite (wrap32_id (ir_bits (w_r w2) - code_bits h1 - code_bits h2)) by lia.
        split; [exact Q8|]. split; [exact Q24|]. split; [exact Q10|]. split; [exact Q27 | exact Q19]. }
      split; [exact Q14'|]. split; [exact Q11'|]. split; [exact Q12'|].
      split; [cbn [lsym_drop w_s wset_r]; exact Es2|].
      split; [cbn [lsym_drop w_c wset_r]; exact Ec2|].
      split; [cbn [lsym_drop w_r wset_r irset_bits irset_hold ir_put]; exact Ep2|].
      split; [cbn [lsym_drop w_r wset_r irset_bits irset_hold ir_left]; exact El2|].
      cbn [lsym_drop w_r w_c wset_r irset_bits irset_hold ir_hold ir_bits ir_have ir_next].
      rewrite !Z.shiftr_div_pow2 by lia.
      rewrite (wrap32_id (ir_bits (w_r w2) - code_bits h1)) by lia.
      rewrite (wrap32_id (ir_bits (w_r w2) - code_bits h1 - code_bits h2)) by lia.
      split; [pose proof (drop_lt (ir_hold (w_r w2)) (ir_bits (w_r w2)) (code_bits h1) Hh2 ltac:(lia)) as D1;
              pose proof (drop_lt (ir_hold (w_r w2) / 2 ^ code_bits h1) (ir_bits (w_r w2) - code_bits h1)
                                  (code_bits h2) D1 ltac:(lia)) as D2;
              exact D2|].
      split; [lia|]. split; [exact Hin2|]. split; [exact NL2|].
      split; [apply (term_ok_mono _ (15 - is_distbits (w_s (b_w b)))); [lia | exact TM2]|]. split; [exact Hc2|].
      cbn [lsym_drop w_s wset_r]. rewrite Es2.
      eapply cell_agree_out; [eapply agree_out_trans; [exact Ag1 | exact Ag2]
                             | intros y Hy Hf; cbn [in_franges] in Hf; unfold IB_FRAME in Hf; lia | lia | lia
                             | exact Clen].
    - (* not a link (16 <= op) *)
      assert (Lop : 16 <= code_op h1).
      { destruct (Z_lt_le_dec (code_op h1) 16) as [Lt|Le]; [|exact Le]. exfalso. apply L. apply land240_small. lia. }
      destruct Cases as [(_ & TM1) | (Op1 & _)]; [|exfalso; lia].
      right.
      destruct (dd_term M1 R1 (ir_hold (w_r w1)) (ir_bits (w_r w1)) h1 Q12 Q23 V8' V24' Hc1 Lop ltac:(lia) Hh64
                  ltac:(lia))
        as (R2 & MS2 & R2_8 & R2_24 & R2_14 & R2_11 & R2_12 & FR2).
      exists h1, (lsym_drop (code_bits h1) w1), R2, M1.
      split; [exact (rest_term (b_w b) h1 w1 E1 L)|].
      split; [exact (msteps_trans s6u_segs _ _ _ MS0 (msteps_trans s6u_segs _ _ _ MS1 MS2))|].
      split; [exact MF1|].
      split.
      { apply (ibmem_same v (bset_w b w1) I0 M1); [exact HM1 | ..]; cbn [b_w bset_w lsym_drop w_s w_c w_r wset_r];
          try reflexivity; repeat split; reflexivity. }
      split; [unfold IBFIX; rewrite !FR2 by reflexivity; exact HF1|].
      split.
      { unfold IBVARS. cbv zeta. cbn [lsym_drop w_r wset_r irset_bits irset_hold ir_hold ir_bits ir_have ir_put ir_left].
        rewrite Z.shiftr_div_pow2 by lia. rewrite wrap32_id by lia.
        split; [exact R2_8|]. split; [exact R2_24|]. rewrite !FR2 by reflexivity.
        split; [exact V10'|]. split; [exact V27' | exact V19']. }
      split; [exact R2_14|]. split; [exact R2_11|]. split; [exact R2_12|].
      split; [cbn [lsym_drop w_s wset_r]; exact Es|].
      split; [cbn [lsym_drop w_c wset_r]; exact Ec|].
      split; [cbn [lsym_drop w_r wset_r irset_bits irset_hold ir_put]; exact Ep|].
      split; [cbn [lsym_drop w_r wset_r irset_bits irset_hold ir_left]; exact El|].
      cbn [lsym_drop w_r w_c wset_r irset_bits irset_hold ir_hold ir_bits ir_have ir_next].
      rewrite Z.shiftr_div_pow2 by lia. rewrite wrap32_id by lia.
      split; [exact (drop_lt _ _ _ Hh1 (conj (proj1 (code_bits_range h1)) Hcb1))|].
      split; [lia|]. split; [exact Hin1|].
      split; [apply is_linkop_false; lia|].
      split; [apply (term_ok_mono _ (is_distbits (w_s (b_w b)))); [lia | exact TM1]|]. split; [exact Hc1|].
      cbn [lsym_drop w_s wset_r]. rewrite Es.
      eapply cell_agree_out; [exact Ag1 | intros y Hy Hf; cbn [in_franges] in Hf; unfold IB_FRAME in Hf; lia
                             | lia | lia | exact Clen].
  Qed.
End Dec.
End FXG.
