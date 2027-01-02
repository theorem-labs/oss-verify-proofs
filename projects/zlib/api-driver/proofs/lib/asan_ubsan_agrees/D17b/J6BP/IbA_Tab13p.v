(* ZIB_P, IbA_Tab13p (mmap-port): the P twin of               (       ): TABLE after in() serves inside the order loop:
   the trip from in()'s return (ol_step_e, IbA_Tab7p.ol_step_b's twin at tab_OR, +0x328), and the zero fill + CODES
   table from the loop's exit (tab_from_X). P's in() return (olre): in() keeps every register but a0 / a2 .. a4, so the
   input count is in a0 and have's register s4 is stale; IBVARS holds again once tab_ord_e copies a0 - 1 to s4. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState Inftrees InftreesCoverage
  InflateFast InflateArms InfBack.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require DPImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P Require Import Segs6p Callee6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S Require Import InflMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflRod6p InflCtx6p Callee6ip.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6BP Require Import IbCtx6p IbLib6p IbPull6p IbMem6p IbMem7p IbMem8p IbA_Tab0p
  IbA_Tab1p IbA_Tab2p IbA_Tab3p IbA_Tab4p IbA_Tab5p IbA_TabMp IbA_TabM2p IbA_TabM3p IbA_Tab6p IbA_Tab7p IbA_Tab8p
  IbA_Tab9p IbA_Tab10p IbA_Tab11p IbA_Tab12p.
Import ListNotations.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.   (*         ,      step 1 (proof only) *)
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Strategy opaque [inflate_table].

Section Res.
  Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.
  Variable v : ibcv.
  Hypothesis C : ibctx v.
  Hypothesis ITABLE : itable_run6p.

  (* zlib 1.4 (                 , STATEMENT EDIT, as IbA_Tab6p.olr / oll): put is s10 (x26), left s4 (x20),
     s0 = state + 160 and s9 = 19 (1.3.1: s0 = 2, s9 = in()'s descriptor) *)
  (** in()'s return in the order loop: the relation (a0 = the input count; s0 = state + 160 and s9 = 19 kept) *)
  Definition olre (bx : ibst) (I0 : Z) (R : bvmap 5 word) (M : word -> option byte) : Prop :=
    let r := w_r (b_w bx) in
    IBMEM v bx I0 M /\ IBFIX v R
    /\ getr R 18 = zw (ir_hold r) /\ getr R 22 = zw (ir_bits r) /\ getr R 10 = zw (ir_have r)
    /\ getr R 26 = zw (bc_W v + ir_put r) /\ getr R 20 = zw (ir_left r)
    /\ getr R 8 = zw (bc_S v + 160) /\ getr R 25 = zw 19 /\ tcells v (w_s (b_w bx)) M
    /\ 0 <= is_have (w_s (b_w bx)) < is_ncode (w_s (b_w bx)) /\ is_ncode (w_s (b_w bx)) <= 19
    /\ 0 <= ir_bits r < 64 /\ 0 <= ir_hold r < 2 ^ ir_bits r
    /\ (forall j, 0 <= j < ir_have r -> 0 <= arr_get (ic_input (w_c (b_w bx))) (ir_next r + j) < 256).

  (** in() served n > 0 bytes in the order loop: the first byte, then the trip *)
  Lemma ol_step_e : forall (bx : ibst) (I0 : Z) (R : bvmap 5 word) (M : word -> option byte),
    olre bx I0 R M -> ir_bits (w_r (b_w bx)) < 3 -> ir_have (w_r (b_w bx)) <> 0 ->
    exists R1 M1 pc, msteps DPImg.psegs (mkst R (zw tab_OR) M s6p_rom) (mkst R1 (zw pc) M1 s6p_rom)
      /\ pc = (if is_have (w_s (b_w bx)) + 1 <? is_ncode (w_s (b_w bx)) then tab_O else tab_X)
      /\ ib_mframe v M M1
      /\ (is_have (w_s (b_w bx)) + 1 < is_ncode (w_s (b_w bx)) ->
          olr v (bset_w bx (ll1_w (pull1 (b_w bx)))) I0 R1 M1)
      /\ (is_have (w_s (b_w bx)) + 1 = is_ncode (w_s (b_w bx)) ->
          olx v (bset_w bx (ll1_w (pull1 (b_w bx)))) I0 R1 M1).
  Proof.
    intros bx I0 R M (HM & HF & V18 & V21 & G10 & V27 & V19 & G8 & G25 & HT & Hh & Hnc & Hb & Hho & Hin) B3 H1.
    pose proof C as C'.
    destruct C' as [_ Csp _ CS _ _ _ _ _ _ _ _ _ _ _ _ CI DIf _ DIS _ _ _ _ OS _ NI DNf _ DNS _ _ Sb].
    destruct Csp as (Csp1 & Csp2 & Csp3 & Csp4). destruct CS as (CS1 & CS2 & CS3).
    destruct CI as (CI1 & CI2 & CI3). destruct NI as (NI1 & NI2 & NI3 & NI4).
    pose proof HM as HM'. destruct HM' as [Mrod _ _ _ _ _ _ Min Mnx (Hv0 & Hv1) _ _ _ _ _ MmF _ MmS _ _ _].
    pose proof HF as (F2 & F26 & F22 & F9 & F23 & F24 & F3 & F4).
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
    destruct (tab_ord_e M R (bc_sp v - 240) (bc_S v) hold bits (ir_have (w_r w)) (I0 + ir_next (w_r w)) byte h nc
                F2 F26 F23 V18 V21 G10 ltac:(lia) ltac:(rewrite Zminus_mod, Csp3; reflexivity) ltac:(lia)
                ltac:(lia) CS3 ltac:(lia) ltac:(lia) ltac:(lia) Hnx Hby ltac:(lia) ltac:(lia) ltac:(left; lia) OS
                ltac:(lia) DnF Mrod Mnx Cby T140 T128 ltac:(intros y Hy; apply MmF; lia)
                ltac:(intros y Hy; apply MmS; lia) ltac:(intros y Hy; apply MmS; lia))
      as (R1 & pc & MS & Epc & R1_18 & R1_21 & R1_11 & R1_10 & R1_20 & R1_12 & FR1).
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
      split; [rewrite Lh; exact R1_11|]. split; [rewrite Lnc; exact R1_10|].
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

  (** from the order loop's exit: the zero fill and the CODES table *)
  Lemma tab_from_X : forall (bx : ibst) (I0 : Z) (R : bvmap 5 word) (M : word -> option byte),
    olx v bx I0 R M -> is_mode (w_s (b_w bx)) = TABLE -> mapped M (bc_sp v - IB_FRAME - 4096) 4096 ->
    lens7 (w_s (b_w bx)) -> arr_len (is_lens (w_s (b_w bx))) = 320 ->
    match tab_z (b_w bx) with
    | ARun true w1 => exists R1 M1, msteps DPImg.psegs (mkst R (zw tab_X) M s6p_rom) (mkst R1 (zw pcb_cl) M1 s6p_rom)
        /\ ib_mframe v M M1 /\ clr v (bset_w bx w1) I0 R1 M1
    | ARun false w1 => exists R1 M1, msteps DPImg.psegs (mkst R (zw tab_X) M s6p_rom) (mkst R1 (zw pcb_disp) M1 s6p_rom)
        /\ ib_mframe v M M1 /\ IBMEM v (bset_w bx w1) I0 M1 /\ IBFIX v R1 /\ IBVARS v w1 R1
        /\ getr R1 10 = zw (is_mode (w_s w1))
    | ALeave w1 => False
    | ARet _ _ => False
    end.
  Proof.
    intros bx I0 R M HX Hmode Hcs L7 Ll.
    rewrite tab_z_eq. unfold abind at 1.
    pose proof (tab_fill v C bx I0 R M HX L7 Ll) as FL.
    destruct (lenlens_while2 19 (b_w bx)) as [[] w4 | wl2 | rc w4] eqn:E2; [| destruct FL | destruct FL].
    destruct FL as (R3 & M3 & MS3 & MF3 & HT3).
    assert (Hm4 : is_mode (w_s w4) = TABLE) by (rewrite (ll2_mode 19 (b_w bx) w4 E2); exact Hmode).
    assert (Hcs3 : mapped M3 (bc_sp v - IB_FRAME - 4096) 4096).
    { intros y Hy. destruct MF3 as (G3 & _). apply G3, Hcs, Hy. }
    destruct (tab_codes v C ITABLE (bset_w bx w4) I0 R3 M3 HT3 Hm4 Hcs3) as (TOk & TBad).
    cbn [b_w bset_w] in TOk, TBad.
    cbv beta.
    destruct (Z.eq_dec (it_ret (tab_itr w4)) 0) as [Ok|Bad].
    - rewrite (tab_it_ok w4 Ok).
      destruct (TOk Ok) as (R4 & M5 & MS4 & MF5 & CL).
      rewrite bset_w_twice in CL. cbn [b_w bset_w] in CL. unfold tab_okw in CL.
      exists R4, M5. split; [exact (msteps_trans DPImg.psegs _ _ _ MS3 MS4)|].
      split; [eapply ib_mframe_trans; [exact MF3 | exact MF5]|]. exact CL.
    - rewrite (tab_it_bad w4 Bad).
      destruct (TBad Bad) as (R4 & M5 & MS4 & MF5 & HMb & HFb & HVb & Gb10).
      rewrite bset_w_twice in HMb. cbn [b_w bset_w] in HMb. unfold tab_badw2 in HMb, HVb.
      exists R4, M5. split; [exact (msteps_trans DPImg.psegs _ _ _ MS3 MS4)|].
      split; [eapply ib_mframe_trans; [exact MF3 | exact MF5]|].
      split; [exact HMb|]. split; [exact HFb|]. split; [exact HVb|]. rewrite Gb10. reflexivity.
  Qed.
End Res.
