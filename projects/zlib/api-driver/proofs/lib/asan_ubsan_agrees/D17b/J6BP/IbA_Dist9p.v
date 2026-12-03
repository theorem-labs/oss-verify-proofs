(*         (ZIB_P,           ): the P twin of           's                the distance symbol, whole: from the
   distance code's setup dd_S (+0xbe0: IBFIX, a2 = -1, s9 = in()'s descriptor), the model's dist_rest up to its tail
   against the machine, over unit-d's IbA_Dist2p / 3p walks (dist-walks-1903) and my IbA_Dist7p / 8p loops. A symbol
   ends at dd_T (+0xd54, the `bnez a0` after DROPBITS(here.bits)) with the model's w3 (dist_rest = dist_tail here w3;
   both levels' bits dropped on the second-level path): a3 = op, a0 = op & 64, s0 = val, s9 = in()'s descriptor,
   s1 = strm (IBFIXL: s8 holds here.bits). A dry input ends at inf_leave, in() having nothing left. The length's cell
   (S + 108) is kept: the decode writes only inside the frame. NEW. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require DPImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState InflateArms InfBack InflateGarbBase
  InflateInv InflateInvTab.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P Require Import Segs6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S Require Import InflMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflRod6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require ZArmsGen.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6BP Require Import IbCtx6p IbLib6p IbPull6p IbMem6p IbIn6p IbRomL6p IbA_LenSym0p
  IbA_LenSym2p IbA_LenTabp IbA_LenSym3p IbA_LenSym4p IbA_LenSym5p IbA_Dist0p IbA_Dist1p IbA_Dist2p IbA_Dist3p
  IbA_Dist7p IbA_Dist8p.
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

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.
Section Dec.
  Variable v : ibcv.
  Hypothesis C : ibctx v.

  (* the leave's post, as LEN's arm needs it (ib_arm_post's BOut) *)
  Definition ds_leave_post (b : ibst) (w1 : iw) (M : word -> option byte) (R1 : bvmap 5 word)
             (M1 : word -> option byte) : Prop :=
    ib_mframe v M M1 /\ IBMEM v (mkB (set_ret (null_in w1) Z_BUF_ERROR) (b_i b) (b_o b)) 0 M1 /\ IBFIXL v R1
    /\ IBVARSL v (set_ret (null_in w1) Z_BUF_ERROR) R1
    /\ getr R1 25 = zw (ir_ret (w_r (set_ret (null_in w1) Z_BUF_ERROR)))
    /\ getr R1 8 = zw (if ir_ret (w_r (set_ret (null_in w1) Z_BUF_ERROR)) =? Z_STREAM_END then 1 else 0).

  (* at dd_T: the state after DROPBITS(here.bits); here's op, op & 64 and val in a3 / a0 / s0 (J6B's, P's registers) *)
  Definition ds_tail_pre (b : ibst) (I0 : Z) (h : Z) (w3 : iw) (M : word -> option byte) (R1 : bvmap 5 word)
             (M1 : word -> option byte) : Prop :=
    (* zlib 1.4 (                 , STATEMENT EDITS in this text, as IbA_LenSym5p's): no `x25 = in()'s descriptor`
       part anywhere; ds_dec takes no `a2 = -1` premise (the setup sets it, IbA_Dist2p); here.bits in x25; the
       link path's spills are strm at FR + 8 and out at FR + 16; put in x26, left in x20 *)
    ib_mframe v M M1 /\ IBMEM v (bset_w b w3) I0 M1 /\ IBFIXL v R1 /\ IBVARS v w3 R1
    /\ getr R1 13 = zw (code_op h) /\ getr R1 10 = zw (Z.land (code_op h) 64) /\ getr R1 8 = zw (code_val h)
    /\ w_s w3 = w_s (b_w b) /\ w_c w3 = w_c (b_w b)
    /\ ir_put (w_r w3) = ir_put (w_r (b_w b)) /\ ir_left (w_r w3) = ir_left (w_r (b_w b))
    /\ 0 <= ir_hold (w_r w3) < 2 ^ ir_bits (w_r w3) /\ 0 <= ir_bits (w_r w3) < 64
    /\ (forall j, 0 <= j < ir_have (w_r w3) -> 0 <= arr_get (ic_input (w_c w3)) (ir_next (w_r w3) + j) < 256)
    /\ is_linkop (code_op h) = false /\ term_ok DISTS 15 h = true /\ 0 <= h < 2 ^ 32
    /\ cell DPImg.psegs M1 (bc_S v + 108) 4 (is_length (w_s w3)).

  Local Lemma dd_ret1_fail' : forall (M0 : word -> option byte) (R0 : bvmap 5 word), getr R0 10 = zw 0 ->
    exists R0', msteps DPImg.psegs (mkst R0 (zw dd_R) M0 s6p_rom)
                  (mkst R0' (zw (addr! (AddrP.f_inflateBack + 0xe94))) M0 s6p_rom)
                /\ (forall q, reg_in q [21]%bv = false -> getr R0' q = getr R0 q).
  Proof. intros M0 R0 H. destruct (dd_ret1_fail M0 R0 H) as (R0' & MS & FR). exists R0'. split; [exact MS | intros q _; apply FR]. Qed.
  Local Lemma dd_ret2_fail' : forall (M0 : word -> option byte) (R0 : bvmap 5 word), getr R0 10 = zw 0 ->
    exists R0', msteps DPImg.psegs (mkst R0 (zw dd_R2) M0 s6p_rom)
                  (mkst R0' (zw (addr! (AddrP.f_inflateBack + 0xf20))) M0 s6p_rom)
                /\ (forall q, reg_in q [21]%bv = false -> getr R0' q = getr R0 q).
  Proof. intros M0 R0 H. destruct (dd_ret2_fail M0 R0 H) as (R0' & MS & FR). exists R0'. split; [exact MS | intros q _; apply FR]. Qed.

  Local Ltac agw :=
    apply agree_out_wbytes; [apply agree_out_refl | lia | rewrite length_Z_to_le_bytes; lia |
                             intros y Hy; rewrite length_Z_to_le_bytes in Hy; cbn [in_franges]; lia].

  Lemma ds_dec : forall (b : ibst) (I0 : Z) (R : bvmap 5 word) (M : word -> option byte) (ext : Z),
    IBMEM v b I0 M -> IBFIX v R -> IBVARS v (b_w b) R ->
    is_mode (w_s (b_w b)) = LEN ->
    tab_ok DISTS (cat (is_codes (w_s (b_w b))) (is_distcode (w_s (b_w b)))) (is_distbits (w_s (b_w b))) ext = true ->
    ext <= cext (is_distcode (w_s (b_w b))) -> ib_cofs (is_distcode (w_s (b_w b))) ->
    0 <= ir_hold (w_r (b_w b)) < 2 ^ ir_bits (w_r (b_w b)) -> 0 <= ir_bits (w_r (b_w b)) < 64 ->
    (forall j, 0 <= j < ir_have (w_r (b_w b)) ->
               0 <= arr_get (ic_input (w_c (b_w b))) (ir_next (w_r (b_w b)) + j) < 256) ->
    snd (ZArmsGen.ib_in (b_i b)) = [] -> zlength (snd (b_i b)) < 2 ^ 31 ->
    cell DPImg.psegs M (bc_S v + 108) 4 (is_length (w_s (b_w b))) ->
    (exists w1 R1 M1, dist_rest (b_w b) = ALeave w1
       /\ msteps DPImg.psegs (mkst R (zw dd_S) M s6p_rom) (mkst R1 (zw pcb_leave) M1 s6p_rom)
       /\ ds_leave_post b w1 M R1 M1)
    \/ (exists h w3 R1 M1, dist_rest (b_w b) = dist_tail h w3
       /\ msteps DPImg.psegs (mkst R (zw dd_S) M s6p_rom) (mkst R1 (zw dd_T) M1 s6p_rom)
       /\ ds_tail_pre b I0 h w3 M R1 M1).
  Proof.
    intros b I0 R M ext HM HF HV Hm T Hext Hcofs Hh Hb Hin Hn Hz Clen.
    pose proof C as C'.
    destruct C' as [Cret Csp CZ CS CC CW DfZ DfS DfC DfW DZS DZC DZW DSC DSW DCW CI DIf DIZ DIS DIC DIW OZ OC OS OW
                    NI DNf DNZ DNS DNC DNW Sb].
    destruct Csp as (Csp1 & Csp2 & Csp3 & Csp4). destruct CS as (CS1 & CS2 & CS3).
    destruct CC as (CC1 & CC2 & CC3). destruct CZ as (CZ1 & CZ2 & CZ3).
    destruct CI as (CI1 & CI2 & CI3). destruct NI as (NI1 & NI2 & NI3 & NI4).
    clear Cret DfZ DfC DfW DZS DZC DZW DSC DSW DCW DIZ DIS DIC DIW OZ OC OS OW DNZ DNS DNC DNW CW Sb DIf DNf.
    assert (Ih : 0 <= AddrP.img_hi) by (apply Z.leb_le; vm_compute; reflexivity).
    pose proof HM as HM'.
    destruct HM' as [Mrod _ _ _ _ _ _ _ _ (Hv0 & Hv1) _ _ _ Mtab Mfr MmF _ MmS _ _ Marr].
    destruct (Mtab Hm) as (_ & T112 & _ & T124 & _).
    destruct Mfr as (_ & F120 & _).
    pose proof HF as (F2 & F26 & F22 & F9 & F23 & F24 & F3 & F4). pose proof HV as (V18 & V21 & V20 & V27 & V19).
    destruct (ib_tab_cells v C _ M _ Mrod Marr Hcofs) as (TAB & TABr & TA0 & TAn).
    pose proof (ib_tab_frame v _ C Hcofs) as TF.
    unfold IB_FRAME in *.
    pose proof (tab1_facts DISTS _ _ ext (ir_hold (w_r (b_w b))) T ltac:(lia)) as (Ix & Rdb & Bcb & _).
    cbv zeta in Ix, Bcb.
    assert (Hh64 : 0 <= ir_hold (w_r (b_w b)) < 2 ^ 64)
      by (assert (2 ^ ir_bits (w_r (b_w b)) <= 2 ^ 64) by (apply Z.pow_le_mono_r; lia); lia).
    assert (CLk : forall M' : word -> option byte, agree_out [(bc_sp v - 240, 240)] M M' ->
                  cell DPImg.psegs M' (bc_S v + 108) 4 (is_length (w_s (b_w b)))).
    { intros M' Ag. eapply cell_agree_out; [exact Ag | intros y Hy Hf; cbn [in_franges] in Hf;
        clear - Hy Hf DfS CS1 CS2; lia | lia | lia | exact Clen]. }
    (* ===== the first level: here, or in()'s entry ===== *)
    assert (L1 : match DECODE1 (is_distcode (w_s (b_w b))) (is_distbits (w_s (b_w b))) (b_w b) with
                 | ARun h1 w1 => exists R1 M1,
                     msteps DPImg.psegs (mkst R (zw dd_S) M s6p_rom) (mkst R1 (zw dd_B) M1 s6p_rom)
                     /\ agree_out [(bc_sp v - 240, 240)] M M1
                     /\ ib_mframe v M M1 /\ IBMEM v (bset_w b w1) I0 M1 /\ IBFIXL v R1 /\ IBVARS v w1 R1
                     /\ getr R1 10 = zw (ib_codeptr v (is_distcode (w_s (b_w b))))
                     /\ getr R1 12 = zw (ib_codeptr v (is_distcode (w_s (b_w b)))
                                         + 4 * BITSv (ir_hold (w_r w1)) (is_distbits (w_s (b_w b))))
                     /\ getr R1 25 = zw (code_bits h1)
                     /\ w_s w1 = w_s (b_w b) /\ w_c w1 = w_c (b_w b)
                     /\ ir_put (w_r w1) = ir_put (w_r (b_w b)) /\ ir_left (w_r w1) = ir_left (w_r (b_w b))
                     /\ 0 <= ir_hold (w_r w1) < 2 ^ ir_bits (w_r w1) /\ 0 <= ir_bits (w_r w1) < 64
                     /\ h1 = cat (is_codes (w_s (b_w b))) (is_distcode (w_s (b_w b)))
                                 (BITSv (ir_hold (w_r w1)) (is_distbits (w_s (b_w b))))
                     /\ code_bits h1 <= ir_bits (w_r w1)
                     /\ (forall j, 0 <= j < ir_have (w_r w1) ->
                                   0 <= arr_get (ic_input (w_c w1)) (ir_next (w_r w1) + j) < 256)
                 | ALeave w1 => exists R1 M1,
                     msteps DPImg.psegs (mkst R (zw dd_S) M s6p_rom) (mkst R1 (zw AddrP.f_ib_in) M1 s6p_rom)
                     /\ ib_mframe v M M1 /\ IBMEM v (bset_w b w1) I0 M1 /\ IBFIXL v R1 /\ ir_have (w_r w1) = 0
                     /\ getr R1 26 = zw (bc_W v + ir_put (w_r w1)) /\ getr R1 20 = zw (ir_left (w_r w1))
                     /\ getr R1 10 = zw (bc_CP v) /\ getr R1 11 = zw (bc_sp v - 240 + 128) /\ getr R1 1 = zw dd_R
                 | ARet _ _ => False
                 end).
    { change (DECODE1 (is_distcode (w_s (b_w b))) (is_distbits (w_s (b_w b))) (b_w b))
        with (DECODE_k 8 (is_distcode (w_s (b_w b))) (fun h => BITSv h (is_distbits (w_s (b_w b)))) code_bits (b_w b)).
      destruct (Z_le_gt_dec (code_bits (cat (is_codes (w_s (b_w b))) (is_distcode (w_s (b_w b)))
                                   (BITSv (ir_hold (w_r (b_w b))) (is_distbits (w_s (b_w b))))))
                            (ir_bits (w_r (b_w b)))) as [Hit|Miss].
      - rewrite decode_k_hit by (rewrite code_at_cat; exact Hit). rewrite code_at_cat.
        destruct (dd_hit1 M R (bc_S v) (ib_codeptr v (is_distcode (w_s (b_w b)))) (cext (is_distcode (w_s (b_w b))))
                    (ir_bits (w_r (b_w b))) (ir_hold (w_r (b_w b))) (is_distbits (w_s (b_w b)))
                    (cat (is_codes (w_s (b_w b))) (is_distcode (w_s (b_w b))))
                    F26 V21 V18 CS1 CS2 CS3 TA0 TAn Hb Hh64 ltac:(lia) ltac:(lia) T124 T112 TAB Hit)
          as (R1 & MS & R1_10 & R1_11 & R1_12 & R1_24 & FR1).
        exists R1, M. split; [exact MS|]. split; [apply agree_out_refl|]. split; [apply ib_mframe_refl|].
        split; [destruct b; exact HM|].
        split; [unfold IBFIXL; rewrite !FR1 by reflexivity; exact (IBFIX_L v R HF)|].
        split; [unfold IBVARS; cbv zeta; rewrite !FR1 by reflexivity; exact HV|].
        split; [exact R1_10|]. split; [exact R1_12|].
        split; [exact R1_24|].
        split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
        split; [exact Hh|]. split; [exact Hb|]. split; [reflexivity|]. split; [exact Hit | exact Hin].
      - apply Z.gt_lt in Miss.
        destruct (dd_miss1 M R (bc_S v) (ib_codeptr v (is_distcode (w_s (b_w b)))) (cext (is_distcode (w_s (b_w b))))
                    (ir_bits (w_r (b_w b))) (ir_hold (w_r (b_w b))) (is_distbits (w_s (b_w b)))
                    (cat (is_codes (w_s (b_w b))) (is_distcode (w_s (b_w b))))
                    F26 V21 V18 CS1 CS2 CS3 TA0 TAn Hb Hh64 ltac:(lia) ltac:(lia) T124 T112 TAB Miss)
          as (R0 & MS0 & R0_8 & R0_10 & R0_11 & R0_12 & R0_24 & FR0).
        assert (HF0 : IBFIXL v R0) by (unfold IBFIXL; rewrite !FR0 by reflexivity; exact (IBFIX_L v R HF)).
        assert (HV0 : IBVARS v (b_w b) R0) by (unfold IBVARS; cbv zeta; rewrite !FR0 by reflexivity; exact HV).
        pose proof (dd_loop1 v C 7 b I0 R0 M ext HM HF0 HV0 R0_8 R0_10 R0_11
                      Hm T Hext Hcofs Hh Hb Hin
                      ltac:(change (Z.of_nat (S 7)) with 8; lia) Miss) as LP.
        destruct (DECODE_k 8 (is_distcode (w_s (b_w b))) (fun h => BITSv h (is_distbits (w_s (b_w b)))) code_bits
                    (b_w b)) as [h1 w1 | w1 | rc w1]; [| | exact LP].
        + destruct LP as (R2 & M2 & MS2 & MF2 & HM2 & HF2 & HV2 & Q10 & Q11 & Q12 & Q24 & Es & Ec & Ep & El
                          & Hh2 & Hb2 & Eh1 & Hcb1 & Hin1 & Ag1).
          exists R2, M2. split; [exact (msteps_trans DPImg.psegs _ _ _ MS0 MS2)|]. split; [exact Ag1|].
          split; [exact MF2|]. split; [exact HM2|]. split; [exact HF2|]. split; [exact HV2|]. split; [exact Q10|].
          split; [exact Q12|]. split; [exact Q24|].
          split; [exact Es|]. split; [exact Ec|]. split; [exact Ep|]. split; [exact El|]. split; [exact Hh2|].
          split; [exact Hb2|]. split; [exact Eh1|]. split; [exact Hcb1 | exact Hin1].
        + destruct LP as (R2 & M2 & MS2 & MF2 & HM2 & HF2 & Hz2 & Q27 & Q19 & Q10 & Q11 & Q1 & _).
          exists R2, M2. split; [exact (msteps_trans DPImg.psegs _ _ _ MS0 MS2)|].
          split; [exact MF2|]. split; [exact HM2|]. split; [exact HF2|]. split; [exact Hz2|]. split; [exact Q27|].
          split; [exact Q19|]. split; [exact Q10|]. split; [exact Q11 | exact Q1]. }
    destruct (DECODE1 (is_distcode (w_s (b_w b))) (is_distbits (w_s (b_w b))) (b_w b)) as [h1 w1 | w1 | rc w1] eqn:E1;
      [| | contradiction].
    2:{ (* no input at the first level *)
      left. exists w1.
      destruct L1 as (R1 & M1 & MS1 & MF1 & HM1 & HF1 & Hz1 & Q27 & Q19 & Q10 & Q11 & Q1).
      destruct (ib_in_null_at v C dd_R b w1 I0 R1 M1 dd_R_ret dd_ret1_fail' HM1 HF1 Hz1 Q27 Q19 Q10 Q11 Q1 Hn Hz)
        as (R2 & M2 & MS2 & MF2 & HM2 & HF2 & HL2 & Q25 & Q8).
      exists R2, M2. unfold ds_leave_post. split; [exact (rest_leave1 (b_w b) w1 E1)|].
      split; [exact (msteps_trans DPImg.psegs _ _ _ MS1 MS2)|].
      split; [eapply ib_mframe_trans; [exact MF1 | exact MF2]|].
      split; [exact HM2|]. split; [exact HF2|]. split; [exact HL2|]. split; [exact Q25 | exact Q8]. }
    destruct L1 as (R1 & M1 & MS1 & Ag1 & MF1 & HM1 & HF1 & HV1 & Q10 & Q12 & Q24 & Es & Ec & Ep & El
                    & Hh1 & Hb1 & Eh1 & Hcb1 & Hin1).
    pose proof HV1 as (V18' & V21' & V20' & V27' & V19'). pose proof HF1 as (F2' & F26' & F22' & F9' & F23' & F3' & F4').
    pose proof (tab1_facts DISTS _ _ ext (ir_hold (w_r w1)) T ltac:(lia)) as X1. cbv zeta in X1.
    rewrite <- Eh1 in X1. destruct X1 as (Ix1 & _ & Bcb1 & Cases).
    assert (Hh64' : 0 <= ir_hold (w_r w1) < 2 ^ 64)
      by (assert (2 ^ ir_bits (w_r w1) <= 2 ^ 64) by (apply Z.pow_le_mono_r; lia); lia).
    pose proof (code_bits_range h1) as Rb1. pose proof (code_val_range h1) as Rv1. pose proof (code_op_range h1) as Ro1.
    pose proof HM1 as HM1'. destruct HM1' as [Mrod1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Marr1].
    cbn [b_w bset_w] in Marr1. rewrite Es in Marr1.
    destruct (ib_tab_cells v C _ M1 _ Mrod1 Marr1 Hcofs) as (TAB1 & _ & _ & _).
    destruct (Z.eqb_spec (Z.land (code_op h1) 240) 0) as [L|L].
    - (* ===== a link (op <= 15): the second level ===== *)
      pose proof (link_op_lt16 h1 L) as L16.
      destruct Cases as [(Cop & TM) | (Op1 & Ob & SUB)].
      { exfalso. apply term_ok_DISTS in TM. destruct TM as (_ & [(O & _) | (O & _)]); [lia | exact (land64_240 _ O L)]. }
      assert (L2b : forall h', 0 <= h' ->
                      0 <= ls_idx2 h1 h' < cext (is_distcode (w_s (b_w b)))
                      /\ code_bits h1 + code_bits (cat (is_codes (w_s (b_w b))) (is_distcode (w_s (b_w b))) (ls_idx2 h1 h'))
                         <= 15).
      { intros h' Hh'. destruct (SUB h' Hh') as (J1 & _ & J3). pose proof (term_ok_bits _ _ _ J3). lia. }
      destruct (L2b (ir_hold (w_r w1)) ltac:(lia)) as (Ix2 & Bs2).
      pose proof (code_bits_range (cat (is_codes (w_s (b_w b))) (is_distcode (w_s (b_w b)))
                                       (ls_idx2 h1 (ir_hold (w_r w1))))) as Rb2.
      (* zlib 1.4 (                 ): the link path spills out (s1) to FR + 16, then strm (s11) to FR + 8 *)
      assert (Ofo : 0 < AddrP.f_ib_out < 2 ^ 63) by (vm_compute; split; reflexivity).
      pose proof (ibmem_spo v C (bset_w b w1) I0 _ 8 (bc_ZP v) ltac:(lia)
                    (ibmem_spo v C (bset_w b w1) I0 M1 16 AddrP.f_ib_out ltac:(lia) HM1)) as HMs.
      unfold IB_FRAME in HMs.
      assert (MFs : ib_mframe v M1 (wbytes (wbytes M1 (zw (bc_sp v - 240 + 16)) (Z_to_le_bytes 8 AddrP.f_ib_out))
                                           (zw (bc_sp v - 240 + 8)) (Z_to_le_bytes 8 (bc_ZP v))))
        by (eapply ib_mframe_trans;
            [| apply ib_mframe_w; unfold IB_FRAME; rewrite ?length_Z_to_le_bytes; lia];
            apply ib_mframe_w; unfold IB_FRAME; rewrite ?length_Z_to_le_bytes; lia).
      assert (Ags : agree_out [(bc_sp v - 240, 240)] M1
                      (wbytes (wbytes M1 (zw (bc_sp v - 240 + 16)) (Z_to_le_bytes 8 AddrP.f_ib_out))
                              (zw (bc_sp v - 240 + 8)) (Z_to_le_bytes 8 (bc_ZP v))))
        by (apply agree_out_wbytes; [agw | lia | rewrite length_Z_to_le_bytes; lia |
                                     intros y Hy; rewrite length_Z_to_le_bytes in Hy; cbn [in_franges]; lia]).
      assert (Csp0 : cell DPImg.psegs (wbytes (wbytes M1 (zw (bc_sp v - 240 + 16)) (Z_to_le_bytes 8 AddrP.f_ib_out))
                                              (zw (bc_sp v - 240 + 8)) (Z_to_le_bytes 8 (bc_ZP v)))
                       (bc_sp v - 240 + 8) 8 (bc_ZP v)) by (apply cell_write_same; lia).
      assert (Csp16 : cell DPImg.psegs (wbytes (wbytes M1 (zw (bc_sp v - 240 + 16)) (Z_to_le_bytes 8 AddrP.f_ib_out))
                                               (zw (bc_sp v - 240 + 8)) (Z_to_le_bytes 8 (bc_ZP v)))
                        (bc_sp v - 240 + 16) 8 AddrP.f_ib_out)
        by (apply cell_write_other; [apply cell_write_same; lia | lia | lia | lia
                                    | rewrite length_Z_to_le_bytes; lia | rewrite length_Z_to_le_bytes; lia]).
      assert (WF : forall x : word, bc_sp v - 240 + 8 <= bv_unsigned x < bc_sp v - 240 + 24 -> M1 x <> None).
      { intros x Hx. destruct MF1 as (G & _). apply G, MmF. lia. }
      assert (HF1s : IBFIXS1 v R1) by (exact (conj F2' (conj F26' (conj F22' (conj (proj1 F23') (conj F3' F4')))))).
      assert (L2 : match DECODE2 (is_distcode (w_s (b_w b))) h1 w1 with
                   | ARun h2 w2 => exists R2 M2,
                       msteps DPImg.psegs (mkst R1 (zw dd_B) M1 s6p_rom) (mkst R2 (zw dd_C2) M2 s6p_rom)
                       /\ agree_out [(bc_sp v - 240, 240)] M1 M2
                       /\ ib_mframe v M1 M2 /\ IBMEM v (bset_w b w2) I0 M2 /\ IBFIXS1 v R2 /\ IBVARS v w2 R2
                       /\ getr R2 25 = zw (code_bits h1)
                       /\ getr R2 12 = zw (ib_codeptr v (is_distcode (w_s (b_w b))) + 4 * ls_idx2 h1 (ir_hold (w_r w2)))
                       /\ getr R2 11 = zw (code_bits h2) /\ cell DPImg.psegs M2 (bc_sp v - 240 + 8) 8 (bc_ZP v)
                       /\ cell DPImg.psegs M2 (bc_sp v - 240 + 16) 8 AddrP.f_ib_out
                       /\ w_s w2 = w_s w1 /\ w_c w2 = w_c w1
                       /\ ir_put (w_r w2) = ir_put (w_r w1) /\ ir_left (w_r w2) = ir_left (w_r w1)
                       /\ 0 <= ir_hold (w_r w2) < 2 ^ ir_bits (w_r w2) /\ 0 <= ir_bits (w_r w2) < 64
                       /\ h2 = cat (is_codes (w_s (b_w b))) (is_distcode (w_s (b_w b))) (ls_idx2 h1 (ir_hold (w_r w2)))
                       /\ code_bits h1 + code_bits h2 <= ir_bits (w_r w2)
                       /\ (forall j, 0 <= j < ir_have (w_r w2) ->
                                     0 <= arr_get (ic_input (w_c w2)) (ir_next (w_r w2) + j) < 256)
                   | ALeave w2 => exists R2 M2,
                       msteps DPImg.psegs (mkst R1 (zw dd_B) M1 s6p_rom) (mkst R2 (zw AddrP.f_ib_in) M2 s6p_rom)
                       /\ ib_mframe v M1 M2 /\ IBMEM v (bset_w b w2) I0 M2 /\ IBFIXS1 v R2 /\ ir_have (w_r w2) = 0
                       /\ cell DPImg.psegs M2 (bc_sp v - 240 + 8) 8 (bc_ZP v)
                       /\ cell DPImg.psegs M2 (bc_sp v - 240 + 16) 8 AddrP.f_ib_out
                       /\ getr R2 20 = zw (ir_left (w_r w2))
                       /\ getr R2 10 = zw (bc_CP v) /\ getr R2 11 = zw (bc_sp v - 240 + 128) /\ getr R2 1 = zw dd_R2
                   | ARet _ _ => False
                   end).
      { change (DECODE2 (is_distcode (w_s (b_w b))) h1 w1)
          with (DECODE_k 8 (is_distcode (w_s (b_w b))) (ls_idx2 h1) (fun here => wrap32 (code_bits h1 + code_bits here)) w1).
        destruct (Z_le_gt_dec (code_bits h1 + code_bits (cat (is_codes (w_s (b_w b))) (is_distcode (w_s (b_w b)))
                                                               (ls_idx2 h1 (ir_hold (w_r w1)))))
                              (ir_bits (w_r w1))) as [Hit2|Miss2].
        - rewrite decode_k_hit by (cbv beta; rewrite code_at_cat, Es, wrap32_id by lia; exact Hit2).
          rewrite code_at_cat, Es.
          destruct (dd_link_hit M1 R1 (bc_sp v - 240) (bc_ZP v) AddrP.f_ib_out (ib_codeptr v (is_distcode (w_s (b_w b))))
                      (cext (is_distcode (w_s (b_w b)))) (BITSv (ir_hold (w_r w1)) (is_distbits (w_s (b_w b))))
                      (ir_hold (w_r w1)) (ir_bits (w_r w1)) (cat (is_codes (w_s (b_w b))) (is_distcode (w_s (b_w b))))
                      F2' F9' (proj2 F23') Q10 Q12 ltac:(rewrite <- Eh1; exact Q24) V18' V21' ltac:(lia)
                      ltac:(rewrite Zminus_mod, Csp3; reflexivity) ltac:(lia) ltac:(lia) TA0 TAn ltac:(lia) ltac:(lia) TAB1
                      ltac:(rewrite <- Eh1; lia) ltac:(rewrite <- Eh1; lia) Hh64' ltac:(rewrite <- Eh1; lia)
                      ltac:(rewrite <- Eh1; lia) WF ltac:(rewrite <- Eh1; exact Hit2))
            as (R2 & MS2 & R2_12 & R2_11 & R2_25 & R2_8 & FR2).
          rewrite <- Eh1 in R2_12, R2_11, R2_25, R2_8.
          exists R2, (wbytes (wbytes M1 (zw (bc_sp v - 240 + 16)) (Z_to_le_bytes 8 AddrP.f_ib_out))
                             (zw (bc_sp v - 240 + 8)) (Z_to_le_bytes 8 (bc_ZP v))).
          split; [exact MS2|]. split; [exact Ags|]. split; [exact MFs|]. split; [exact HMs|].
          split; [unfold IBFIXS1; rewrite !FR2 by reflexivity; exact HF1s|].
          split; [unfold IBVARS; cbv zeta; rewrite !FR2 by reflexivity; exact HV1|].
          split; [rewrite FR2 by reflexivity; exact Q24|]. split; [exact R2_12|]. split; [exact R2_11|].
          split; [exact Csp0|]. split; [exact Csp16|].
          split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
          split; [exact Hh1|]. split; [exact Hb1|]. split; [reflexivity|]. split; [exact Hit2 | exact Hin1].
        - apply Z.gt_lt in Miss2.
          destruct (dd_link_miss M1 R1 (bc_sp v - 240) (bc_ZP v) AddrP.f_ib_out (ib_codeptr v (is_distcode (w_s (b_w b))))
                      (cext (is_distcode (w_s (b_w b)))) (BITSv (ir_hold (w_r w1)) (is_distbits (w_s (b_w b))))
                      (ir_hold (w_r w1)) (ir_bits (w_r w1)) (cat (is_codes (w_s (b_w b))) (is_distcode (w_s (b_w b))))
                      F2' F9' (proj2 F23') Q10 Q12 ltac:(rewrite <- Eh1; exact Q24) V18' V21' ltac:(lia)
                      ltac:(rewrite Zminus_mod, Csp3; reflexivity) ltac:(lia) ltac:(lia) TA0 TAn ltac:(lia) ltac:(lia) TAB1
                      ltac:(rewrite <- Eh1; lia) ltac:(rewrite <- Eh1; lia) Hh64' ltac:(rewrite <- Eh1; lia)
                      ltac:(rewrite <- Eh1; lia) WF ltac:(rewrite <- Eh1; exact Miss2))
            as (R2 & MS2 & R2_12 & R2_11 & R2_25 & R2_8 & R2_9 & FR2).
          rewrite <- Eh1 in R2_12, R2_11, R2_25, R2_8.
          assert (HF2s : IBFIXS1 v R2) by (unfold IBFIXS1; rewrite !FR2 by reflexivity; exact HF1s).
          assert (HV2 : IBVARS v (b_w (bset_w b w1)) R2)
            by (unfold IBVARS; cbv zeta; rewrite !FR2 by reflexivity; exact HV1).
          pose proof (dd_loop2 v C 7 (bset_w b w1) I0 R2 _ h1 HMs HF2s HV2
                        ltac:(cbn [b_w bset_w]; rewrite Es; exact Hm) ltac:(cbn [b_w bset_w]; rewrite Es; exact Hcofs)
                        R2_9 ltac:(rewrite FR2 by reflexivity; cbn [b_w bset_w]; rewrite Es; exact Q10)
                        ltac:(rewrite FR2 by reflexivity; exact Q24) R2_8 R2_25 ltac:(unfold IB_FRAME; exact Csp0)
                        ltac:(unfold IB_FRAME; exact Csp16) ltac:(lia) ltac:(lia) ltac:(cbn [b_w bset_w]; rewrite Es; exact L2b) Hh1
                        ltac:(cbn [b_w bset_w]; lia) Hin1 ltac:(change (Z.of_nat (S 7)) with 8; cbn [b_w bset_w]; lia)
                        ltac:(cbn [b_w bset_w]; rewrite Es; exact Miss2)) as LP.
          change (b_w (bset_w b w1)) with w1 in LP. rewrite Es in LP.
          destruct (DECODE_k 8 (is_distcode (w_s (b_w b))) (ls_idx2 h1) (fun here => wrap32 (code_bits h1 + code_bits here))
                      w1) as [h2 w2 | w2 | rc w2]; [| | exact LP].
          + destruct LP as (R3 & M3 & MS3 & MF3 & HM3 & HF3 & HV3 & Q9 & Q10' & Q24' & Q8 & Q25' & Q12' & Q11' & Qsp
                            & Qsp16 & Es2 & Ec2 & Ep2 & El2 & Hh2 & Hb2 & Eh2 & Hcb2 & Hin2 & Ag3).
            exists R3, M3. split; [exact (msteps_trans DPImg.psegs _ _ _ MS2 MS3)|].
            split; [eapply agree_out_trans; [exact Ags | unfold IB_FRAME in Ag3; exact Ag3]|].
            split; [eapply ib_mframe_trans; [exact MFs | exact MF3]|].
            split; [exact HM3|]. split; [exact HF3|]. split; [exact HV3|]. split; [exact Q24'|].
            split; [exact Q12'|]. split; [exact Q11'|]. split; [unfold IB_FRAME in Qsp; exact Qsp|].
            split; [unfold IB_FRAME in Qsp16; exact Qsp16|].
            split; [rewrite Es2, Es; reflexivity|]. split; [exact Ec2|]. split; [exact Ep2|]. split; [exact El2|].
            split; [exact Hh2|]. split; [exact Hb2|]. split; [exact Eh2|]. split; [exact Hcb2 | exact Hin2].
          + destruct LP as (R3 & M3 & MS3 & MF3 & HM3 & HF3 & Hz3 & Qsp & Qsp16 & Q19 & Q10' & Q11' & Q1 & _).
            exists R3, M3. split; [exact (msteps_trans DPImg.psegs _ _ _ MS2 MS3)|].
            split; [eapply ib_mframe_trans; [exact MFs | exact MF3]|].
            split; [exact HM3|]. split; [exact HF3|]. split; [exact Hz3|].
            split; [unfold IB_FRAME in Qsp; exact Qsp|]. split; [unfold IB_FRAME in Qsp16; exact Qsp16|].
            split; [exact Q19|]. split; [exact Q10'|].
            split; [exact Q11' | exact Q1]. }
      destruct (DECODE2 (is_distcode (w_s (b_w b))) h1 w1) as [h2 w2 | w2 | rc w2] eqn:E2; [| | contradiction].
      2:{ (* no input at the second level *)
        left. exists w2.
        destruct L2 as (R2 & M2 & MS2 & MF2 & HM2 & (G2 & G26 & G22 & G23 & G3 & G4) & Hz2 & Qsp & Qsp16 & Q19 & Q10'
                        & Q11 & Q1).
        destruct (ib_in_null_at_s1 v C dd_R2 b w2 I0 R2 M2 dd_R2_ret dd_ret2_fail' HM2 ltac:(unfold IB_FRAME; exact Qsp)
                    ltac:(unfold IB_FRAME; exact Qsp16) G2 G26 G22 G23 G3 G4 Hz2 Q19 Q10' Q11 Q1 Hn Hz)
          as (R3 & M3 & MS3 & MF3 & HM3 & HF3 & HL3 & Q25' & Q8).
        exists R3, M3. unfold ds_leave_post. split; [exact (rest_leave2 (b_w b) h1 w1 w2 E1 L E2)|].
        split; [exact (msteps_trans DPImg.psegs _ _ _ MS1 (msteps_trans DPImg.psegs _ _ _ MS2 MS3))|].
        split; [eapply ib_mframe_trans; [exact MF1 | eapply ib_mframe_trans; [exact MF2 | exact MF3]]|].
        split; [exact HM3|]. split; [exact HF3|]. split; [exact HL3|]. split; [exact Q25' | exact Q8]. }
      right.
      destruct L2 as (R2 & M2 & MS2 & Ag2 & MF2 & HM2 & HF2 & HV2 & Q24' & Q12' & Q11' & Qsp & Qsp16 & Es2 & Ec2 & Ep2
                      & El2 & Hh2 & Hb2 & Eh2 & Hcb2 & Hin2).
      pose proof HF2 as (G2 & G26 & G22 & G23 & G3 & G4). pose proof HV2 as (W18 & W21 & W20 & W27 & W19).
      destruct (SUB (ir_hold (w_r w2)) ltac:(lia)) as (_ & NL2 & TM2). rewrite <- Eh2 in NL2, TM2.
      pose proof (term_ok_bits _ _ _ TM2) as Bcb2.
      assert (F120' : cell DPImg.psegs M2 (bc_sp v - 240 + 120) 8 (bc_CP v)).
      { pose proof HM2 as HM2'. destruct HM2' as [_ _ _ _ _ _ _ _ _ _ _ _ _ _ Mfr2 _ _ _ _ _ _].
        destruct Mfr2 as (_ & F & _). unfold IB_FRAME in F. exact F. }
      pose proof HM2 as HM2'. destruct HM2' as [Mrod2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Marr2].
      cbn [b_w bset_w] in Marr2. rewrite Es2, Es in Marr2.
      destruct (ib_tab_cells v C _ M2 _ Mrod2 Marr2 Hcofs) as (TAB2 & _ & _ & _).
      destruct (dd_end2 M2 R2 (bc_sp v - 240) (bc_ZP v) AddrP.f_ib_out (ib_codeptr v (is_distcode (w_s (b_w b))))
                  (cext (is_distcode (w_s (b_w b)))) (ls_idx2 h1 (ir_hold (w_r w2))) (code_bits h1) (ir_hold (w_r w2))
                  (ir_bits (w_r w2)) (cat (is_codes (w_s (b_w b))) (is_distcode (w_s (b_w b))))
                  G2 Q12' ltac:(rewrite <- Eh2; exact Q11') Q24' W18 W21 ltac:(lia)
                  ltac:(rewrite Zminus_mod, Csp3; reflexivity) ltac:(lia) ltac:(lia) TA0 TAn
                  ltac:(destruct (L2b (ir_hold (w_r w2)) ltac:(lia)) as (J & _); exact J) TAB2 ltac:(lia)
                  ltac:(assert (2 ^ ir_bits (w_r w2) <= 2 ^ 64) by (apply Z.pow_le_mono_r; lia); lia)
                  ltac:(rewrite <- Eh2; lia) Qsp Qsp16)
        as (R3 & MS3 & R3_18 & R3_21 & R3_24 & R3_8 & R3_13 & R3_10 & R3_9 & R3_25 & FR3).
      rewrite <- Eh2 in R3_18, R3_21, R3_24, R3_8, R3_13, R3_10.
      exists h2, (lsym_drop (code_bits h2) (lsym_drop (code_bits h1) w2)), R3, M2.
      split; [exact (rest_link (b_w b) h1 w1 h2 w2 E1 L E2)|].
      split; [exact (msteps_trans DPImg.psegs _ _ _ MS1 (msteps_trans DPImg.psegs _ _ _ MS2 MS3))|].
      unfold ds_tail_pre.
      split; [eapply ib_mframe_trans; [exact MF1 | exact MF2]|].
      split.
      { apply (ibmem_same v (bset_w b w2) I0 _ _ HM2); cbn [b_w bset_w lsym_drop w_s w_c w_r wset_r];
          try reflexivity; repeat split; reflexivity. }
      split; [unfold IBFIXL; refine (conj _ (conj _ (conj _ (conj R3_9 (conj (conj _ R3_25) (conj _ _))))));
              rewrite FR3 by reflexivity; assumption|].
      split.
      { unfold IBVARS. cbv zeta. cbn [lsym_drop w_r wset_r irset_bits irset_hold ir_hold ir_bits ir_have ir_put ir_left].
        rewrite !Z.shiftr_div_pow2 by lia.
        rewrite (wrap32_id (ir_bits (w_r w2) - code_bits h1)) by lia.
        rewrite (wrap32_id (ir_bits (w_r w2) - code_bits h1 - code_bits h2)) by lia.
        split; [exact R3_18|]. split; [exact R3_21|]. rewrite !FR3 by reflexivity.
        split; [exact W20|]. split; [exact W27 | exact W19]. }
      split; [exact R3_13|]. split; [exact R3_10|]. split; [exact R3_8|].
      split; [cbn [lsym_drop w_s wset_r]; rewrite Es2, Es; reflexivity|].
      split; [cbn [lsym_drop w_c wset_r]; rewrite Ec2; exact Ec|].
      split; [cbn [lsym_drop w_r wset_r irset_bits irset_hold ir_put]; rewrite Ep2; exact Ep|].
      split; [cbn [lsym_drop w_r wset_r irset_bits irset_hold ir_left]; rewrite El2; exact El|].
      cbn [lsym_drop w_r w_c w_s wset_r irset_bits irset_hold ir_hold ir_bits ir_have ir_next].
      rewrite !Z.shiftr_div_pow2 by lia.
      rewrite (wrap32_id (ir_bits (w_r w2) - code_bits h1)) by lia.
      rewrite (wrap32_id (ir_bits (w_r w2) - code_bits h1 - code_bits h2)) by lia.
      split; [pose proof (drop_lt (ir_hold (w_r w2)) (ir_bits (w_r w2)) (code_bits h1) Hh2 ltac:(lia)) as D1;
              pose proof (drop_lt (ir_hold (w_r w2) / 2 ^ code_bits h1) (ir_bits (w_r w2) - code_bits h1)
                                  (code_bits h2) D1 ltac:(lia)) as D2;
              exact D2|].
      split; [lia|]. split; [exact Hin2|]. split; [exact NL2|].
      split; [apply (term_ok_mono _ (15 - is_distbits (w_s (b_w b)))); [lia | exact TM2]|].
      split; [rewrite Eh2; apply TABr; destruct (L2b (ir_hold (w_r w2)) ltac:(lia)) as (J & _); lia|].
      rewrite Es2, Es. apply CLk. eapply agree_out_trans; [exact Ag1 | exact Ag2].
    - (* ===== not a link (op >= 16) ===== *)
      assert (Lop : 16 <= code_op h1).
      { destruct (Z_lt_le_dec (code_op h1) 16) as [Lt|Ge]; [|exact Ge].
        exfalso. apply L. apply land240_small. lia. }
      destruct Cases as [(_ & TM1) | (Op1 & _)]; [|exfalso; lia].
      right.
      destruct (dd_term M1 R1 (ib_codeptr v (is_distcode (w_s (b_w b)))) (cext (is_distcode (w_s (b_w b))))
                  (BITSv (ir_hold (w_r w1)) (is_distbits (w_s (b_w b)))) (ir_hold (w_r w1)) (ir_bits (w_r w1))
                  (cat (is_codes (w_s (b_w b))) (is_distcode (w_s (b_w b))))
                  Q12 ltac:(rewrite <- Eh1; exact Q24) V18' V21' TA0 TAn ltac:(lia) TAB1 ltac:(rewrite <- Eh1; lia)
                  Hh64' ltac:(rewrite <- Eh1; lia))
        as (R2 & MS2 & R2_18 & R2_21 & R2_13 & R2_8 & R2_10 & FR2).
      rewrite <- Eh1 in R2_18, R2_21, R2_13, R2_8, R2_10.
      exists h1, (lsym_drop (code_bits h1) w1), R2, M1.
      split; [exact (rest_term (b_w b) h1 w1 E1 L)|].
      split; [exact (msteps_trans DPImg.psegs _ _ _ MS1 MS2)|].
      unfold ds_tail_pre.
      split; [exact MF1|].
      split.
      { apply (ibmem_same v (bset_w b w1) I0 _ _ HM1); cbn [b_w bset_w lsym_drop w_s w_c w_r wset_r];
          try reflexivity; repeat split; reflexivity. }
      split; [unfold IBFIXL; rewrite !FR2 by reflexivity; exact HF1|].
      split.
      { unfold IBVARS. cbv zeta. cbn [lsym_drop w_r wset_r irset_bits irset_hold ir_hold ir_bits ir_have ir_put ir_left].
        rewrite Z.shiftr_div_pow2 by lia. rewrite wrap32_id by lia.
        split; [exact R2_18|]. split; [exact R2_21|]. rewrite !FR2 by reflexivity.
        split; [exact V20'|]. split; [exact V27' | exact V19']. }
      split; [exact R2_13|]. split; [exact R2_10|]. split; [exact R2_8|].
      split; [cbn [lsym_drop w_s wset_r]; exact Es|].
      split; [cbn [lsym_drop w_c wset_r]; exact Ec|].
      split; [cbn [lsym_drop w_r wset_r irset_bits irset_hold ir_put]; exact Ep|].
      split; [cbn [lsym_drop w_r wset_r irset_bits irset_hold ir_left]; exact El|].
      cbn [lsym_drop w_r w_c w_s wset_r irset_bits irset_hold ir_hold ir_bits ir_have ir_next].
      rewrite Z.shiftr_div_pow2 by lia. rewrite wrap32_id by lia.
      split; [exact (drop_lt _ _ _ Hh1 (conj (proj1 (code_bits_range h1)) Hcb1))|].
      split; [lia|]. split; [exact Hin1|].
      split; [apply is_linkop_false; lia|].
      split; [apply (term_ok_mono _ (is_distbits (w_s (b_w b)))); [lia | exact TM1]|].
      split; [rewrite Eh1; apply TABr; lia|].
      rewrite Es. apply CLk. exact Ag1.
  Qed.
End Dec.
End FXG.
