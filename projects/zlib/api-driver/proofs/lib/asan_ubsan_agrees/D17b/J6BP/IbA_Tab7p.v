(* ZIB_P, IbA_Tab7p (mmap-port): the P twin of              (       ): TABLE's order loop over the walk's relation, one
   trip at a time on IbA_Tab2p / Tab3p's walks (ol_step_a: bits >= 3; ol_step_b: a byte off next; ol_call: in() with no
   input), and the loop (tab_oloop) against lenlens_while1. P keeps have in a1, ncode in a0 and 2 in s0 at the head
   (IbA_Tab6p.olr), so no frame cell is read in the loop. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState Inftrees InflateFast InflateArms InfBack.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P Require Import Segs6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S Require Import InflMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require DPImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflRod6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6BP Require Import IbCtx6p IbLib6p IbPull6p IbMem6p IbMem7p IbA_Tab0p
  IbA_Tab1p IbA_Tab2p IbA_Tab3p IbA_Tab5p IbA_TabMp IbA_TabM2p IbA_Tab6p.
Import ListNotations.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.   (*         ,      step 1 (proof only) *)
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Strategy opaque [inflate_table].

Section OSteps.
  Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.
  Variable v : ibcv.
  Hypothesis C : ibctx v.

  (** bits >= 3: one trip, no byte taken *)
  Lemma ol_step_a : forall (bx : ibst) (I0 : Z) (R : bvmap 5 word) (M : word -> option byte),
    olr v bx I0 R M -> 3 <= ir_bits (w_r (b_w bx)) ->
    exists R1 M1 pc, msteps DPImg.psegs (mkst R (zw tab_O) M s6p_rom) (mkst R1 (zw pc) M1 s6p_rom)
      /\ pc = (if is_have (w_s (b_w bx)) + 1 <? is_ncode (w_s (b_w bx)) then tab_O else tab_X)
      /\ ib_mframe v M M1
      /\ (is_have (w_s (b_w bx)) + 1 < is_ncode (w_s (b_w bx)) -> olr v (bset_w bx (ll1_w (b_w bx))) I0 R1 M1)
      /\ (is_have (w_s (b_w bx)) + 1 = is_ncode (w_s (b_w bx)) -> olx v (bset_w bx (ll1_w (b_w bx))) I0 R1 M1).
  Proof.
    intros bx I0 R M (HM & HF & HV & G11 & G10 & G8 & G25 & HT & Hh & Hnc & Hb & Hho & Hin) B3.
    pose proof C as C'.
    destruct C' as [_ Csp _ CS _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ OS _ _ _ _ _ _ _ Sb].
    destruct Csp as (Csp1 & Csp2 & Csp3 & Csp4). destruct CS as (CS1 & CS2 & CS3).
    pose proof HM as HM'. destruct HM' as [Mrod _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ MmS _ _ _].
    pose proof HF as (F2 & F26 & F22 & F9 & F23 & F24 & F3 & F4). pose proof HV as (V18 & V21 & V20 & V27 & V19).
    pose proof HT as (T128 & T132 & T136 & T140).
    unfold IB_FRAME in *.
    assert (HMw : IBMEM v (bset_w bx (b_w bx)) I0 M) by (destruct bx; exact HM).
    set (w := b_w bx) in *. set (h := is_have (w_s w)) in *. set (nc := is_ncode (w_s w)) in *.
    set (hold := ir_hold (w_r w)) in *. set (bits := ir_bits (w_r w)) in *.
    assert (P7 : 2 ^ bits <= 2 ^ 63) by (apply Z.pow_le_mono_r; lia).
    destruct (tab_ord_a M R (bc_S v) hold bits h nc F26 F23 V18 V21 G11 G10 ltac:(lia) ltac:(lia) CS3
                ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) OS Mrod ltac:(intros y Hy; apply MmS; lia)
                ltac:(intros y Hy; apply MmS; lia))
      as (R1 & pc & MS & Epc & R1_18 & R1_21 & R1_11 & R1_12 & FR1).
    destruct (ol_mem v C bx I0 M w HMw HT ltac:(lia) ltac:(lia)) as (HM1 & HT1 & MF1).
    exists R1. eexists. exists pc. split; [exact MS|]. split; [exact Epc|]. split; [exact MF1|].
    (* the trip's model state *)
    assert (Lh : is_have (w_s (ll1_w w)) = h + 1) by (unfold ll1_w; cbn [w_s is_have iset_have]; apply wrap32_id; lia).
    assert (Lnc : is_ncode (w_s (ll1_w w)) = nc) by reflexivity.
    assert (Lhold : ir_hold (w_r (ll1_w w)) = hold / 2 ^ 3)
      by (unfold ll1_w; cbn [w_r ir_hold irset_bits irset_hold]; apply Z.shiftr_div_pow2; lia).
    assert (Lbits : ir_bits (w_r (ll1_w w)) = bits - 3)
      by (unfold ll1_w; cbn [w_r ir_bits irset_bits irset_hold]; apply wrap32_id; lia).
    assert (Lhv : ir_have (w_r (ll1_w w)) = ir_have (w_r w)) by reflexivity.
    assert (Lnx : ir_next (w_r (ll1_w w)) = ir_next (w_r w)) by reflexivity.
    assert (Lin : ic_input (w_c (ll1_w w)) = ic_input (w_c w)) by reflexivity.
    assert (Lp : ir_put (w_r (ll1_w w)) = ir_put (w_r w)) by reflexivity.
    assert (Ll : ir_left (w_r (ll1_w w)) = ir_left (w_r w)) by reflexivity.
    assert (HF1 : IBFIX v R1) by (unfold IBFIX; rewrite !FR1 by reflexivity; exact HF).
    assert (HV1 : IBVARS v (ll1_w w) R1).
    { unfold IBVARS. cbv zeta. rewrite Lhold, Lbits, Lhv, Lp, Ll.
      split; [exact R1_18|]. split; [exact R1_21|]. rewrite !FR1 by reflexivity.
      split; [exact V20|]. split; [exact V27 | exact V19]. }
    assert (Hho1 : 0 <= hold / 2 ^ 3 < 2 ^ (bits - 3)).
    { split; [apply Z.div_pos; lia|]. apply Z.div_lt_upper_bound; [lia|].
      rewrite <- Z.pow_add_r by lia. replace (3 + (bits - 3)) with bits by lia. lia. }
    assert (Hin1 : forall j, 0 <= j < ir_have (w_r (ll1_w w)) ->
              0 <= arr_get (ic_input (w_c (ll1_w w))) (ir_next (w_r (ll1_w w)) + j) < 256).
    { intros j Hj. rewrite Lin, Lnx. apply Hin. rewrite <- Lhv. exact Hj. }
    split.
    - intros Hlt. unfold olr. cbn [b_w bset_w].
      split; [exact HM1|]. split; [exact HF1|]. split; [exact HV1|].
      split; [rewrite Lh; exact R1_11|]. split; [rewrite Lnc, FR1 by reflexivity; exact G10|].
      split; [rewrite FR1 by reflexivity; exact G8|]. split; [rewrite FR1 by reflexivity; exact G25|].
      split; [exact HT1|].
      rewrite Lh, Lnc, Lhold, Lbits. split; [lia|]. split; [lia|]. split; [lia|]. split; [exact Hho1 | exact Hin1].
    - intros Heq. unfold olx. cbn [b_w bset_w].
      split; [exact HM1|]. split; [exact HF1|]. split; [exact HV1|]. split; [exact HT1|].
      rewrite Lh, Lnc, Lhold, Lbits. split; [lia|]. split; [lia|].
      split; [exact R1_11|]. split; [exact R1_12|].
      split; [split; [rewrite FR1 by reflexivity; exact G8 | rewrite FR1 by reflexivity; exact G25]|].
      split; [lia|]. split; [exact Hho1 | exact Hin1].
  Qed.

  (** bits < 3 with input: one byte off next, then the trip *)
  Lemma ol_step_b : forall (bx : ibst) (I0 : Z) (R : bvmap 5 word) (M : word -> option byte),
    olr v bx I0 R M -> ir_bits (w_r (b_w bx)) < 3 -> ir_have (w_r (b_w bx)) <> 0 ->
    exists R1 M1 pc, msteps DPImg.psegs (mkst R (zw tab_O) M s6p_rom) (mkst R1 (zw pc) M1 s6p_rom)
      /\ pc = (if is_have (w_s (b_w bx)) + 1 <? is_ncode (w_s (b_w bx)) then tab_O else tab_X)
      /\ ib_mframe v M M1
      /\ (is_have (w_s (b_w bx)) + 1 < is_ncode (w_s (b_w bx)) ->
          olr v (bset_w bx (ll1_w (pull1 (b_w bx)))) I0 R1 M1)
      /\ (is_have (w_s (b_w bx)) + 1 = is_ncode (w_s (b_w bx)) ->
          olx v (bset_w bx (ll1_w (pull1 (b_w bx)))) I0 R1 M1).
  Proof.
    intros bx I0 R M (HM & HF & HV & G11 & G10 & G8 & G25 & HT & Hh & Hnc & Hb & Hho & Hin) B3 H1.
    pose proof C as C'.
    destruct C' as [_ Csp _ CS _ _ _ _ _ _ _ _ _ _ _ _ CI DIf _ DIS _ _ _ _ OS _ NI DNf _ DNS _ _ Sb].
    destruct Csp as (Csp1 & Csp2 & Csp3 & Csp4). destruct CS as (CS1 & CS2 & CS3).
    destruct CI as (CI1 & CI2 & CI3). destruct NI as (NI1 & NI2 & NI3 & NI4).
    pose proof HM as HM'. destruct HM' as [Mrod _ _ _ _ _ _ Min Mnx (Hv0 & Hv1) _ _ _ _ _ MmF _ MmS _ _ _].
    pose proof HF as (F2 & F26 & F22 & F9 & F23 & F24 & F3 & F4). pose proof HV as (V18 & V21 & V20 & V27 & V19).
    pose proof HT as (T128 & T132 & T136 & T140).
    unfold IB_FRAME in *.
    assert (HMw : IBMEM v (bset_w bx (b_w bx)) I0 M) by (destruct bx; exact HM).
    set (w := b_w bx) in *. set (h := is_have (w_s w)) in *. set (nc := is_ncode (w_s w)) in *.
    set (hold := ir_hold (w_r w)) in *. set (bits := ir_bits (w_r w)) in *.
    destruct Hv1 as [Hv1|Hv1]; [contradiction|].
    assert (Hh31 : ir_have (w_r w) < 2 ^ 31) by (clear - Hv1 CI3 NI3; lia).
    assert (Hnx : 1 <= I0 + ir_next (w_r w) < 2 ^ 63 - 1) by (clear - Hv1 Hv0 H1 NI1 NI2 NI4 CI1 CI2; lia).
    assert (DnF : I0 + ir_next (w_r w) + 1 <= bc_sp v - 240 + 128 \/ bc_sp v - 240 + 136 <= I0 + ir_next (w_r w))
      by (clear - Hv1 Hv0 H1 DIf DNf; lia).
    pose proof (Min 0 ltac:(lia)) as Cby. cbv beta in Cby. rewrite Z.mul_0_r, !Z.add_0_r in Cby.
    pose proof (Hin 0 ltac:(lia)) as Hby. rewrite Z.add_0_r in Hby.
    set (byte := arr_get (ic_input (w_c w)) (ir_next (w_r w))) in *.
    assert (P2 : 2 ^ bits <= 2 ^ 2) by (apply Z.pow_le_mono_r; lia).
    assert (P0 : 0 < 2 ^ bits) by (apply Z.pow_pos_nonneg; lia).
    destruct (tab_ord_b M R (bc_sp v - 240) (bc_S v) hold bits (ir_have (w_r w)) (I0 + ir_next (w_r w)) byte h nc
                F2 F26 F23 V18 V21 V20 G11 G10 ltac:(lia) ltac:(rewrite Zminus_mod, Csp3; reflexivity) ltac:(lia)
                ltac:(lia) CS3 ltac:(lia) ltac:(lia) ltac:(lia) Hnx Hby ltac:(lia) ltac:(lia) OS ltac:(lia) DnF Mrod
                Mnx Cby ltac:(intros y Hy; apply MmF; lia) ltac:(intros y Hy; apply MmS; lia)
                ltac:(intros y Hy; apply MmS; lia))
      as (R1 & pc & MS & Epc & R1_18 & R1_21 & R1_11 & R1_20 & R1_12 & FR1).
    (* the pull *)
    pose proof (ibmem_pull1 v C (bset_w bx w) I0 M HMw ltac:(cbn [b_w bset_w]; lia)) as HMp. cbn [b_w bset_w] in HMp.
    unfold IB_FRAME in HMp.
    set (Mp := wbytes M (zw (bc_sp v - 240 + 128)) (Z_to_le_bytes 8 (I0 + ir_next (w_r w) + 1))) in *.
    assert (HMp' : IBMEM v (bset_w bx (pull1 w)) I0 Mp) by exact HMp.
    assert (HTp : tcells v (w_s (pull1 w)) Mp).
    { change (w_s (pull1 w)) with (w_s w). unfold tcells. subst Mp.
      split; [apply cell_write_other; [exact T128| ..]; rewrite ?length_Z_to_le_bytes; lia|].
      split; [apply cell_write_other; [exact T132| ..]; rewrite ?length_Z_to_le_bytes; lia|].
      split; [apply cell_write_other; [exact T136| ..]; rewrite ?length_Z_to_le_bytes; lia|].
      apply cell_write_other; [exact T140| ..]; rewrite ?length_Z_to_le_bytes; lia. }
    assert (Ph : ir_hold (w_r (pull1 w)) = hold + byte * 2 ^ bits) by (apply tab_pull1_hold; fold hold bits byte; lia).
    assert (Pb : ir_bits (w_r (pull1 w)) = bits + 8)
      by (unfold pull1; cbn [w_r wset_r ir_bits]; apply wrap32_id; lia).
    assert (Pv : ir_have (w_r (pull1 w)) = ir_have (w_r w) - 1)
      by (unfold pull1; cbn [w_r wset_r ir_have]; apply wrap32_id; lia).
    destruct (ol_mem v C bx I0 Mp (pull1 w) HMp' HTp ltac:(change (w_s (pull1 w)) with (w_s w); lia)
                ltac:(rewrite Ph; clear - Hho Hby P0; nia)) as (HM1 & HT1 & MF1).   (*                nia on 3 facts *)
    change (w_s (pull1 w)) with (w_s w) in HM1, HT1, MF1. fold h in HM1, HT1, MF1. rewrite Ph in HM1, HT1, MF1.
    exists R1. eexists. exists pc. split; [exact MS|]. split; [exact Epc|].
    split; [eapply ib_mframe_trans; [| exact MF1]; subst Mp; apply ib_mframe_w; rewrite ?length_Z_to_le_bytes;
            unfold IB_FRAME; lia|].
    (* the trip's model state *)
    set (wp := pull1 w) in *.
    assert (Lh : is_have (w_s (ll1_w wp)) = h + 1) by (unfold ll1_w; cbn [w_s is_have iset_have]; apply wrap32_id; lia).
    assert (Lnc : is_ncode (w_s (ll1_w wp)) = nc) by reflexivity.
    assert (Lhold : ir_hold (w_r (ll1_w wp)) = (hold + byte * 2 ^ bits) / 2 ^ 3)
      by (unfold ll1_w; cbn [w_r ir_hold irset_bits irset_hold]; rewrite Ph; apply Z.shiftr_div_pow2; lia).
    assert (Lbits : ir_bits (w_r (ll1_w wp)) = bits + 5)
      by (unfold ll1_w; cbn [w_r ir_bits irset_bits irset_hold]; rewrite Pb; rewrite wrap32_id by lia; lia).
    assert (Lhv : ir_have (w_r (ll1_w wp)) = ir_have (w_r w) - 1) by exact Pv.
    assert (Lnx : ir_next (w_r (ll1_w wp)) = ir_next (w_r w) + 1) by reflexivity.
    assert (Lin : ic_input (w_c (ll1_w wp)) = ic_input (w_c w)) by reflexivity.
    assert (Lp : ir_put (w_r (ll1_w wp)) = ir_put (w_r w)) by reflexivity.
    assert (Ll : ir_left (w_r (ll1_w wp)) = ir_left (w_r w)) by reflexivity.
    assert (HF1 : IBFIX v R1) by (unfold IBFIX; rewrite !FR1 by reflexivity; exact HF).
    assert (HV1 : IBVARS v (ll1_w wp) R1).
    { unfold IBVARS. cbv zeta. rewrite Lhold, Lbits, Lhv, Lp, Ll.
      split; [exact R1_18|]. split; [exact R1_21|]. split; [exact R1_20|]. rewrite !FR1 by reflexivity.
      split; [exact V27 | exact V19]. }
    assert (Hho1 : 0 <= (hold + byte * 2 ^ bits) / 2 ^ 3 < 2 ^ (bits + 5)).
    { pose proof (pull1_lt hold bits byte ltac:(lia) ltac:(lia) Hby) as L8.
      (*                each bound on the facts it needs (was nia / lia over the whole context) *)
      split; [apply Z.div_pos; [clear - Hho Hby P0; nia | lia]|]. apply Z.div_lt_upper_bound; [lia|].
      rewrite <- Z.pow_add_r by lia. replace (3 + (bits + 5)) with (bits + 8) by lia. clear - L8; lia. }
    assert (Hin1 : forall j, 0 <= j < ir_have (w_r (ll1_w wp)) ->
              0 <= arr_get (ic_input (w_c (ll1_w wp))) (ir_next (w_r (ll1_w wp)) + j) < 256).
    { intros j Hj. rewrite Lin, Lnx, Lhv in *. replace (ir_next (w_r w) + 1 + j) with (ir_next (w_r w) + (1 + j)) by lia.
      apply Hin. lia. }
    split.
    - intros Hlt. unfold olr. cbn [b_w bset_w].
      split; [exact HM1|]. split; [exact HF1|]. split; [exact HV1|].
      split; [rewrite Lh; exact R1_11|]. split; [rewrite Lnc, FR1 by reflexivity; exact G10|].
      split; [rewrite FR1 by reflexivity; exact G8|]. split; [rewrite FR1 by reflexivity; exact G25|].
      split; [exact HT1|].
      rewrite Lh, Lnc, Lhold, Lbits. split; [lia|]. split; [lia|]. split; [lia|]. split; [exact Hho1 | exact Hin1].
    - intros Heq. unfold olx. cbn [b_w bset_w].
      split; [exact HM1|]. split; [exact HF1|]. split; [exact HV1|]. split; [exact HT1|].
      rewrite Lh, Lnc, Lhold, Lbits. split; [lia|]. split; [lia|].
      split; [exact R1_11|]. split; [exact R1_12|].
      split; [split; [rewrite FR1 by reflexivity; exact G8 | rewrite FR1 by reflexivity; exact G25]|].
      split; [lia|]. split; [exact Hho1 | exact Hin1].
  Qed.

  (** bits < 3 and no input: up to in() *)
  Lemma ol_call : forall (bx : ibst) (I0 : Z) (R : bvmap 5 word) (M : word -> option byte),
    olr v bx I0 R M -> ir_bits (w_r (b_w bx)) < 3 -> ir_have (w_r (b_w bx)) = 0 ->
    exists R1, msteps DPImg.psegs (mkst R (zw tab_O) M s6p_rom) (mkst R1 (zw AddrP.f_ib_in) M s6p_rom)
      /\ oll v bx I0 R1 M.
  Proof.
    intros bx I0 R M (HM & HF & HV & G11 & G10 & G8 & G25 & HT & Hh & Hnc & Hb & Hho & Hin) B3 H0.
    pose proof C as C'.
    destruct C' as [_ Csp _ _ CC _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _].
    destruct Csp as (Csp1 & Csp2 & Csp3 & Csp4). destruct CC as (CC1 & CC2 & CC3).
    pose proof HF as (F2 & F26 & F22 & F9 & F23 & F24 & F3 & F4). pose proof HV as (V18 & V21 & V20 & V27 & V19).
    (* zlib 1.4 (                 ): in()'s descriptor comes from the frame cell FR + 120 (IBMEM's ibframe) *)
    pose proof HM as HM'. destruct HM' as [_ _ _ _ _ _ _ _ _ _ _ _ _ _ Mfr _ _ _ _ _ _].
    destruct Mfr as (_ & F120 & _).
    unfold IB_FRAME in *. rewrite H0 in V20.
    destruct (tab_ord_call M R (bc_sp v - 240) (bc_CP v) (ir_bits (w_r (b_w bx))) F2 V21 V20 F22 F120 ltac:(lia)
                ltac:(rewrite Zminus_mod, Csp3; reflexivity) ltac:(lia) ltac:(lia))
      as (R1 & MS & R1_10 & R1_11 & R1_1 & FR1).
    exists R1. split; [exact MS|].
    unfold oll. split; [exact HM|]. split; [unfold IBFIX; rewrite !FR1 by reflexivity; exact HF|].
    split; [exact HT|]. split; [lia|]. split; [lia|]. split; [exact H0|]. split; [lia|]. split; [exact Hho|].
    split; [rewrite FR1 by reflexivity; exact V18|]. split; [rewrite FR1 by reflexivity; exact V21|].
    split; [rewrite FR1 by reflexivity; exact V27|]. split; [rewrite FR1 by reflexivity; exact V19|].
    split; [exact R1_10|]. split; [unfold IB_FRAME; exact R1_11|]. split; [exact R1_1|].
    split; [rewrite FR1 by reflexivity; exact G8 | rewrite FR1 by reflexivity; exact G25].
  Qed.

  (** the loop *)
  Lemma tab_oloop : forall (k : nat) (bx : ibst) (I0 : Z) (R : bvmap 5 word) (M : word -> option byte),
    olr v bx I0 R M -> is_ncode (w_s (b_w bx)) - is_have (w_s (b_w bx)) <= Z.of_nat k ->
    match lenlens_while1 k (b_w bx) with
    | ARun _ w1 => exists R1 M1, msteps DPImg.psegs (mkst R (zw tab_O) M s6p_rom) (mkst R1 (zw tab_X) M1 s6p_rom)
        /\ ib_mframe v M M1 /\ olx v (bset_w bx w1) I0 R1 M1
    | ALeave w1 => exists R1 M1, msteps DPImg.psegs (mkst R (zw tab_O) M s6p_rom) (mkst R1 (zw AddrP.f_ib_in) M1 s6p_rom)
        /\ ib_mframe v M M1 /\ oll v (bset_w bx w1) I0 R1 M1
    | ARet _ _ => False
    end.
  Proof.
    induction k as [|k IH]; intros bx I0 R M HO Hk.
    { exfalso. destruct HO as (_ & _ & _ & _ & _ & _ & _ & _ & Hh & _). cbn in Hk. lia. }
    pose proof HO as (HM & HF & HV & G11 & G10 & G8 & G25 & HT & Hh & Hnc & Hb & Hho & Hin).
    assert (Hlt : (is_have (w_s (b_w bx)) <? is_ncode (w_s (b_w bx))) = true) by (apply Z.ltb_lt; lia).
    destruct (Z_lt_le_dec (ir_bits (w_r (b_w bx))) 3) as [B3|B3].
    - destruct (Z.eq_dec (ir_have (w_r (b_w bx))) 0) as [H0|H1].
      + (* in() *)
        rewrite (ll1_leave0 k (b_w bx) (b_w bx) Hlt (tb_needbits3_leave (b_w bx) ltac:(lia) H0)).
        destruct (ol_call bx I0 R M HO B3 H0) as (R1 & MS & HL).
        exists R1, M. split; [exact MS|]. split; [apply ib_mframe_refl|]. destruct bx; exact HL.
      + (* a byte, then the trip *)
        rewrite (ll1_trip0 k (b_w bx) (pull1 (b_w bx)) Hlt (tb_needbits3_pull (b_w bx) ltac:(lia) H1)).
        destruct (ol_step_b bx I0 R M HO B3 H1) as (R1 & M1 & pc & MS & Epc & MF & Pr & Px).
        destruct (Z.ltb_spec (is_have (w_s (b_w bx)) + 1) (is_ncode (w_s (b_w bx)))) as [Lt|Ge].
        * subst pc. specialize (IH _ I0 R1 M1 (Pr Lt)).
          cbn [b_w bset_w] in IH.
          assert (Hk' : is_ncode (w_s (ll1_w (pull1 (b_w bx)))) - is_have (w_s (ll1_w (pull1 (b_w bx)))) <= Z.of_nat k).
          { unfold ll1_w. cbn [w_s is_ncode is_have iset_have iset_lens pull1 wset_r]. rewrite wrap32_id by lia. lia. }
          specialize (IH Hk').
          destruct (lenlens_while1 k (ll1_w (pull1 (b_w bx)))) as [[] w2 | w2 | rc w2]; [| | exact IH].
          -- destruct IH as (R2 & M2 & MS2 & MF2 & HX). exists R2, M2.
             split; [exact (msteps_trans DPImg.psegs _ _ _ MS MS2)|]. split; [eapply ib_mframe_trans; [exact MF | exact MF2]|].
             exact HX.
          -- destruct IH as (R2 & M2 & MS2 & MF2 & HL). exists R2, M2.
             split; [exact (msteps_trans DPImg.psegs _ _ _ MS MS2)|]. split; [eapply ib_mframe_trans; [exact MF | exact MF2]|].
             exact HL.
        * assert (Eq : is_have (w_s (b_w bx)) + 1 = is_ncode (w_s (b_w bx))) by lia.
          subst pc.
          assert (Ex : lenlens_while1 k (ll1_w (pull1 (b_w bx))) = ARun tt (ll1_w (pull1 (b_w bx)))).
          { destruct k as [|k]; [reflexivity|]. apply ll1_exit0. apply Z.ltb_ge.
            unfold ll1_w. cbn [w_s is_ncode is_have iset_have iset_lens pull1 wset_r]. rewrite wrap32_id by lia. lia. }
          rewrite Ex. exists R1, M1. split; [exact MS|]. split; [exact MF|]. exact (Px Eq).
    - (* bits >= 3: the trip *)
      rewrite (ll1_trip0 k (b_w bx) (b_w bx) Hlt (tb_needbits3_noop (b_w bx) B3)).
      destruct (ol_step_a bx I0 R M HO B3) as (R1 & M1 & pc & MS & Epc & MF & Pr & Px).
      destruct (Z.ltb_spec (is_have (w_s (b_w bx)) + 1) (is_ncode (w_s (b_w bx)))) as [Lt|Ge].
      + subst pc. specialize (IH _ I0 R1 M1 (Pr Lt)).
        cbn [b_w bset_w] in IH.
        assert (Hk' : is_ncode (w_s (ll1_w (b_w bx))) - is_have (w_s (ll1_w (b_w bx))) <= Z.of_nat k).
        { unfold ll1_w. cbn [w_s is_ncode is_have iset_have iset_lens]. rewrite wrap32_id by lia. lia. }
        specialize (IH Hk').
        destruct (lenlens_while1 k (ll1_w (b_w bx))) as [[] w2 | w2 | rc w2]; [| | exact IH].
        * destruct IH as (R2 & M2 & MS2 & MF2 & HX). exists R2, M2.
          split; [exact (msteps_trans DPImg.psegs _ _ _ MS MS2)|]. split; [eapply ib_mframe_trans; [exact MF | exact MF2]|].
          exact HX.
        * destruct IH as (R2 & M2 & MS2 & MF2 & HL). exists R2, M2.
          split; [exact (msteps_trans DPImg.psegs _ _ _ MS MS2)|]. split; [eapply ib_mframe_trans; [exact MF | exact MF2]|].
          exact HL.
      + assert (Eq : is_have (w_s (b_w bx)) + 1 = is_ncode (w_s (b_w bx))) by lia.
        subst pc.
        assert (Ex : lenlens_while1 k (ll1_w (b_w bx)) = ARun tt (ll1_w (b_w bx))).
        { destruct k as [|k]; [reflexivity|]. apply ll1_exit0. apply Z.ltb_ge.
          unfold ll1_w. cbn [w_s is_ncode is_have iset_have iset_lens]. rewrite wrap32_id by lia. lia. }
        rewrite Ex. exists R1, M1. split; [exact MS|]. split; [exact MF|]. exact (Px Eq).
  Qed.
End OSteps.
