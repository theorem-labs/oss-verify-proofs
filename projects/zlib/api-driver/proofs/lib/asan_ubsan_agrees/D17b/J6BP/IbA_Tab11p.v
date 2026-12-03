(* ZIB_P, IbA_Tab11p (mmap-port): the P twin of               (       ): TABLE after NEEDBITS(14), composed
   (tab_t14): from the counts (tab_E, +0x258) against the model's tab_chk (tab_hw w1): BAD at the dispatch (too many
   symbols, or the code-length code not built; a0 = mode), CODELENS' entry (clr at pcb_cl), or in() asked from the
   order loop with no input (oll at in()'s entry). P keeps in()'s descriptor in s9 from the arm's entry on (s9 = CP, a
   premise here, as tab_need's post gives it). *)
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
  IbA_Tab1p IbA_Tab2p IbA_Tab4p IbA_TabMp IbA_TabM2p IbA_TabM3p IbA_Tab6p IbA_Tab7p IbA_Tab8p IbA_Tab9p IbA_Tab10p.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Strategy opaque [inflate_table].

Lemma bset_w_twice : forall (b : ibst) (x y : iw), bset_w (bset_w b x) y = bset_w b y.
Proof. reflexivity. Qed.
Lemma bset_w_self : forall (b : ibst), bset_w b (b_w b) = b.
Proof. intros [w i o]. reflexivity. Qed.

Section T14.
  Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.
  Variable v : ibcv.
  Hypothesis C : ibctx v.
  Hypothesis ITABLE : itable_run6p.

  (* the four counter stores of the decode over the relation, the model's counts in place *)
  Lemma t14_counts : forall (bx : ibst) (I0 : Z) (M : word -> option byte) (x1 x2 x3 : Z),
    IBMEM v bx I0 M ->
    IBMEM v (bset_w bx (tab_hw (b_w bx))) I0
      (wbytes (wbytes (wbytes M (zw (bc_S v + 144)) (Z_to_le_bytes 4 x1)) (zw (bc_S v + 148)) (Z_to_le_bytes 4 x2))
              (zw (bc_S v + 152)) (Z_to_le_bytes 4 x3)).
  Proof.
    intros bx I0 M x1 x2 x3 HM.
    pose proof (ibmem_sfree v C bx I0 M (bc_S v + 144) (Z_to_le_bytes 4 x1) HM
                  ltac:(right; right; rewrite length_Z_to_le_bytes; lia)) as H1.
    pose proof (ibmem_sfree v C bx I0 _ (bc_S v + 148) (Z_to_le_bytes 4 x2) H1
                  ltac:(right; right; rewrite length_Z_to_le_bytes; lia)) as H2.
    pose proof (ibmem_sfree v C bx I0 _ (bc_S v + 152) (Z_to_le_bytes 4 x3) H2
                  ltac:(right; right; rewrite length_Z_to_le_bytes; lia)) as H3.
    apply (ibmem_same v bx I0 _ (tab_hw (b_w bx)) H3); try reflexivity. repeat split.
  Qed.

  Lemma tab_t14 : forall (bx : ibst) (I0 : Z) (R : bvmap 5 word) (M : word -> option byte),
    (* zlib 1.4 (                 , STATEMENT EDIT, read off inflateBack + 0x188 / + 0x244 `li s9,19`): in the
       TABLE arm s9 is the constant 19 from the arm's entry on (1.3.1: in()'s descriptor): the fourth premise is
       `x25 = 19` *)
    IBMEM v bx I0 M -> IBFIX v R -> IBVARS v (b_w bx) R -> getr R 25 = zw 19 ->
    14 <= ir_bits (w_r (b_w bx)) < 64 -> 0 <= ir_hold (w_r (b_w bx)) < 2 ^ ir_bits (w_r (b_w bx)) ->
    (forall j, 0 <= j < ir_have (w_r (b_w bx)) ->
          0 <= arr_get (ic_input (w_c (b_w bx))) (ir_next (w_r (b_w bx)) + j) < 256) ->
    is_mode (w_s (b_w bx)) = TABLE -> mapped M (bc_sp v - IB_FRAME - 4096) 4096 ->
    match tab_chk (tab_hw (b_w bx)) with
    | ARun true w1 => exists R1 M1, msteps DPImg.psegs (mkst R (zw tab_E) M s6p_rom) (mkst R1 (zw pcb_cl) M1 s6p_rom)
        /\ ib_mframe v M M1 /\ clr v (bset_w bx w1) I0 R1 M1
    | ARun false w1 => exists R1 M1, msteps DPImg.psegs (mkst R (zw tab_E) M s6p_rom) (mkst R1 (zw pcb_disp) M1 s6p_rom)
        /\ ib_mframe v M M1 /\ IBMEM v (bset_w bx w1) I0 M1 /\ IBFIX v R1 /\ IBVARS v w1 R1
        /\ getr R1 10 = zw (is_mode (w_s w1))
    | ALeave w1 => exists R1 M1, msteps DPImg.psegs (mkst R (zw tab_E) M s6p_rom) (mkst R1 (zw AddrP.f_ib_in) M1 s6p_rom)
        /\ ib_mframe v M M1 /\ oll v (bset_w bx w1) I0 R1 M1
    | ARet _ _ => False
    end.
  Proof.
    intros bx I0 R M HM HF HV G25 Hb Hh Hin Hmode Hcs.
    pose proof C as C'.
    destruct C' as [_ Csp CZ CS _ _ DfZ DfS _ _ DZS _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Sb].
    destruct Csp as (Csp1 & Csp2 & Csp3 & Csp4). destruct CS as (CS1 & CS2 & CS3). destruct CZ as (CZ1 & CZ2 & CZ3).
    pose proof HM as HM'. destruct HM' as [_ _ _ _ _ _ _ _ _ _ _ _ _ _ Mfr MmF MmZ MmS _ _ Marr].
    destruct Mfr as (_ & _ & _ & _ & F96 & _ & _ & _ & _ & F72 & _).
    pose proof HF as (F2 & F26 & F22 & F9 & F23 & F24 & F3 & F4). pose proof HV as (V18 & V21 & V20 & V27 & V19).
    unfold IB_FRAME in *.
    set (w := b_w bx) in *.
    set (hold := ir_hold (w_r w)) in *. set (bits := ir_bits (w_r w)) in *.
    destruct (hw_vals w ltac:(lia) ltac:(lia)) as (Enl & End & Enc & Eh & Eb).
    fold hold bits in Enl, End, Enc, Eh, Eb.
    assert (Ph : 2 ^ bits <= 2 ^ 63) by (apply Z.pow_le_mono_r; lia).
    assert (Hh64 : 0 <= hold < 2 ^ 64) by lia.
    assert (B5 : 0 <= hold mod 2 ^ 5 < 32) by (apply Z.mod_pos_bound; lia).
    assert (B10 : 0 <= hold mod 2 ^ 10 / 2 ^ 5 < 32).
    { pose proof (Z.mod_pos_bound hold (2 ^ 10) ltac:(lia)). split; [apply Z.div_pos; lia|].
      apply Z.div_lt_upper_bound; lia. }
    assert (B14 : 0 <= hold mod 2 ^ 14 / 2 ^ 10 < 16).
    { pose proof (Z.mod_pos_bound hold (2 ^ 14) ltac:(lia)). split; [apply Z.div_pos; lia|].
      apply Z.div_lt_upper_bound; lia. }
    destruct ((286 <? is_nlen (w_s (tab_hw w))) || (30 <? is_ndist (w_s (tab_hw w)))) eqn:Hck.
    - (* too many symbols: BAD *)
      rewrite (tab_chk_bad _ Hck).
      assert (Hbad : 29 < hold mod 2 ^ 5 \/ 30 <= hold mod 2 ^ 10 / 2 ^ 5).
      { rewrite Enl, End in Hck. apply Bool.orb_true_iff in Hck. destruct Hck as [H|H]; apply Z.ltb_lt in H; lia. }
      destruct (tab_dec_bad M R (bc_sp v - 240) (bc_S v) (bc_ZP v) hold bits F2 F26 F9 V18 V21 ltac:(lia)
                  ltac:(rewrite Zminus_mod, Csp3; reflexivity) ltac:(lia) CS3 ltac:(lia) CZ3 Hh64 ltac:(lia) Hbad
                  ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) F96
                  ltac:(intros y Hy; apply MmS; lia) ltac:(intros y Hy; apply MmZ; lia) ltac:(intros y Hy; apply MmS; lia))
        as (R1 & MS & R1_18 & R1_21 & R1_10 & FR1).
      pose proof (t14_counts bx I0 M (hold mod 2 ^ 14 / 2 ^ 10 + 4) (hold mod 2 ^ 5 + 257) (hold mod 2 ^ 10 / 2 ^ 5 + 1) HM)
        as HM3.
      fold w in HM3.
      pose proof (ibmem_gobad v C (bset_w bx (tab_hw w)) I0 _ MSG_too_many_length_or_distance_symbols HM3) as HM5.
      rewrite bset_w_twice in HM5. cbn [b_w bset_w] in HM5.
      exists R1. eexists. split; [exact MS|].
      split.
      { eapply ib_mframe_trans; [| apply ib_mframe_w; rewrite ?length_Z_to_le_bytes; unfold IB_FRAME; lia].
        eapply ib_mframe_trans; [| apply ib_mframe_w; rewrite ?length_Z_to_le_bytes; unfold IB_FRAME; lia].
        eapply ib_mframe_trans; [| apply ib_mframe_w; rewrite ?length_Z_to_le_bytes; unfold IB_FRAME; lia].
        eapply ib_mframe_trans; [| apply ib_mframe_w; rewrite ?length_Z_to_le_bytes; unfold IB_FRAME; lia].
        apply ib_mframe_w; rewrite ?length_Z_to_le_bytes; unfold IB_FRAME; lia. }
      split; [unfold tab_badw; exact HM5|].
      split; [unfold IBFIX; rewrite !FR1 by reflexivity; exact HF|].
      split.
      { unfold IBVARS, tab_badw. cbv zeta. cbn [w_r wset_s wset_c].
        rewrite Eh, Eb. split; [exact R1_18|]. split; [exact R1_21|].
        change (ir_have (w_r (tab_hw w))) with (ir_have (w_r w)). change (ir_put (w_r (tab_hw w))) with (ir_put (w_r w)).
        change (ir_left (w_r (tab_hw w))) with (ir_left (w_r w)).
        rewrite !FR1 by reflexivity. split; [exact V20|]. split; [exact V27 | exact V19]. }
      exact R1_10.
    - (* the counts are in range: the order loop *)
      rewrite (tab_chk_ok _ Hck).
      assert (Hok : hold mod 2 ^ 5 <= 29 /\ hold mod 2 ^ 10 / 2 ^ 5 < 30).
      { rewrite Enl, End in Hck. apply Bool.orb_false_iff in Hck. destruct Hck as [H1 H2].
        apply Z.ltb_ge in H1. apply Z.ltb_ge in H2. lia. }
      destruct (tab_dec_ok M R (bc_sp v - 240) (bc_S v) hold bits F2 F26 V18 V21 ltac:(lia)
                  ltac:(rewrite Zminus_mod, Csp3; reflexivity) ltac:(lia) CS3 Hh64 ltac:(lia) (proj1 Hok) (proj2 Hok)
                  ltac:(lia) F72 ltac:(intros y Hy; apply MmS; lia))
        as (R1 & MS & R1_18 & R1_21 & R1_8 & R1_10 & R1_11 & FR1).
      set (w2 := tab_h0 (tab_hw w)).
      pose proof (t14_counts bx I0 M (hold mod 2 ^ 14 / 2 ^ 10 + 4) (hold mod 2 ^ 5 + 257) (hold mod 2 ^ 10 / 2 ^ 5 + 1) HM)
        as HM3.
      fold w in HM3.
      pose proof (ibmem_sfree v C (bset_w bx (tab_hw w)) I0 _ (bc_S v + 156) (Z_to_le_bytes 4 0) HM3
                    ltac:(right; right; rewrite length_Z_to_le_bytes; lia)) as HM4.
      pose proof (ibmem_same v (bset_w bx (tab_hw w)) I0 _ w2 HM4) as HM5.
      rewrite bset_w_twice in HM5.
      assert (HM6 : IBMEM v (bset_w bx w2) I0
                (wbytes (wbytes (wbytes (wbytes M (zw (bc_S v + 144)) (Z_to_le_bytes 4 (hold mod 2 ^ 14 / 2 ^ 10 + 4)))
                                        (zw (bc_S v + 148)) (Z_to_le_bytes 4 (hold mod 2 ^ 5 + 257)))
                                (zw (bc_S v + 152)) (Z_to_le_bytes 4 (hold mod 2 ^ 10 / 2 ^ 5 + 1)))
                        (zw (bc_S v + 156)) (Z_to_le_bytes 4 0)))
        by (apply HM5; try reflexivity; repeat split).
      clear HM3 HM4 HM5.
      set (M4 := wbytes (wbytes (wbytes (wbytes M (zw (bc_S v + 144)) (Z_to_le_bytes 4 (hold mod 2 ^ 14 / 2 ^ 10 + 4)))
                                        (zw (bc_S v + 148)) (Z_to_le_bytes 4 (hold mod 2 ^ 5 + 257)))
                                (zw (bc_S v + 152)) (Z_to_le_bytes 4 (hold mod 2 ^ 10 / 2 ^ 5 + 1)))
                        (zw (bc_S v + 156)) (Z_to_le_bytes 4 0)) in *.
      assert (MF4 : ib_mframe v M M4).
      { subst M4.
        eapply ib_mframe_trans; [| apply ib_mframe_w; rewrite ?length_Z_to_le_bytes; unfold IB_FRAME; lia].
        eapply ib_mframe_trans; [| apply ib_mframe_w; rewrite ?length_Z_to_le_bytes; unfold IB_FRAME; lia].
        eapply ib_mframe_trans; [| apply ib_mframe_w; rewrite ?length_Z_to_le_bytes; unfold IB_FRAME; lia].
        apply ib_mframe_w; rewrite ?length_Z_to_le_bytes; unfold IB_FRAME; lia. }
      assert (Ew2h : is_have (w_s w2) = 0) by reflexivity.
      assert (Ew2 : ir_hold (w_r w2) = hold / 2 ^ 14 /\ ir_bits (w_r w2) = bits - 14 /\ ir_have (w_r w2) = ir_have (w_r w)
                    /\ ir_next (w_r w2) = ir_next (w_r w) /\ ic_input (w_c w2) = ic_input (w_c w)
                    /\ ir_put (w_r w2) = ir_put (w_r w) /\ ir_left (w_r w2) = ir_left (w_r w)
                    /\ is_ncode (w_s w2) = hold mod 2 ^ 14 / 2 ^ 10 + 4 /\ is_nlen (w_s w2) = hold mod 2 ^ 5 + 257
                    /\ is_ndist (w_s w2) = hold mod 2 ^ 10 / 2 ^ 5 + 1 /\ is_mode (w_s w2) = TABLE
                    /\ is_lens (w_s w2) = is_lens (w_s w)).
      { subst w2. unfold tab_h0. cbn [w_s w_r w_c wset_s is_ncode is_nlen is_ndist is_mode is_lens iset_have].
        rewrite Enc, Enl, End, Eh, Eb. repeat split; try reflexivity. exact Hmode. }
      destruct Ew2 as (Q18 & Q21 & Q20 & Qnx & Qin & Q27 & Q19 & Qnc & Qnl & Qnd & Qmd & Qlens).
      assert (HO : olr v (bset_w bx w2) I0 R1 M4).
      { unfold olr. cbn [b_w bset_w].
        split; [exact HM6|]. split; [unfold IBFIX; rewrite !FR1 by reflexivity; exact HF|].
        split.
        { unfold IBVARS. cbv zeta. rewrite Q18, Q21, Q20, Q27, Q19. split; [exact R1_18|]. split; [exact R1_21|].
          rewrite !FR1 by reflexivity. split; [exact V20|]. split; [exact V27 | exact V19]. }
        split; [rewrite Ew2h; exact R1_11|].
        split; [rewrite Qnc; exact R1_10|].
        split; [exact R1_8|].
        split; [rewrite FR1 by reflexivity; exact G25|].
        split.
        { unfold tcells. rewrite Qnc, Qnl, Qnd, Ew2h. subst M4.
          split; [apply cell_write_other; [apply cell_write_other; [apply cell_write_other; [apply cell_write_same; lia | ..] | ..] | ..];
                  rewrite ?length_Z_to_le_bytes; lia|].
          split; [apply cell_write_other; [apply cell_write_other; [apply cell_write_same; lia | ..] | ..];
                  rewrite ?length_Z_to_le_bytes; lia|].
          split; [apply cell_write_other; [apply cell_write_same; lia | ..]; rewrite ?length_Z_to_le_bytes; lia|].
          apply cell_write_same; lia. }
        rewrite Ew2h, Qnc, Q18, Q21, Q20, Qnx, Qin.
        split; [lia|]. split; [lia|]. split; [lia|].
        split.
        { split; [apply Z.div_pos; lia|]. apply Z.div_lt_upper_bound; [lia|].
          rewrite <- Z.pow_add_r by lia. replace (14 + (bits - 14)) with bits by lia. lia. }
        exact Hin. }
      pose proof (tab_oloop v C 19 (bset_w bx w2) I0 R1 M4 HO ltac:(cbn [b_w bset_w]; rewrite Ew2h, Qnc; lia)) as OL.
      cbn [b_w bset_w] in OL.
      fold w2. unfold abind at 1.
      destruct (lenlens_while1 19 w2) as [[] w3 | wl | rc w3] eqn:E1; [| | exact OL].
      + (* the order loop ended: the zero fill, then the CODES table *)
        destruct OL as (R2 & M2 & MS2 & MF2 & HX).
        cbv beta. rewrite tab_z_eq. unfold abind at 1.
        destruct (ll1_lens7 19 w2 w3 E1 ltac:(intros j Hj; rewrite Ew2h in Hj; lia)
                    ltac:(rewrite Qlens; destruct Marr as (L1 & _); exact L1) ltac:(lia) ltac:(lia) ltac:(lia))
          as (L7 & Ll & _).
        pose proof (tab_fill v C (bset_w bx w3) I0 R2 M2 HX L7 Ll) as FL. cbn [b_w bset_w] in FL.
        destruct (lenlens_while2 19 w3) as [[] w4 | wl2 | rc w4] eqn:E2; [| destruct FL | destruct FL].
        destruct FL as (R3 & M3 & MS3 & MF3 & HT).
        assert (Hm4 : is_mode (w_s w4) = TABLE)
          by (rewrite (ll2_mode 19 w3 w4 E2), (ll1_mode 19 w2 w3 E1 ltac:(lia)); exact Qmd).
        assert (Hcs3 : mapped M3 (bc_sp v - IB_FRAME - 4096) 4096).
        { intros y Hy. destruct MF3 as (G3 & _). destruct MF2 as (G2 & _). destruct MF4 as (G4 & _).
          apply G3, G2, G4, Hcs, Hy. }
        destruct (tab_codes v C ITABLE (bset_w bx w4) I0 R3 M3 HT Hm4 Hcs3) as (TOk & TBad).
        cbn [b_w bset_w] in TOk, TBad.
        cbv beta.
        destruct (Z.eq_dec (it_ret (tab_itr w4)) 0) as [Ok|Bad].
        * rewrite (tab_it_ok w4 Ok).
          destruct (TOk Ok) as (R4 & M5 & MS4 & MF5 & CL).
          rewrite bset_w_twice in CL. cbn [b_w bset_w] in CL. unfold tab_okw in CL.
          exists R4, M5.
          split; [exact (msteps_trans DPImg.psegs _ _ _ MS (msteps_trans DPImg.psegs _ _ _ MS2
                         (msteps_trans DPImg.psegs _ _ _ MS3 MS4)))|].
          split; [eapply ib_mframe_trans; [exact MF4|]; eapply ib_mframe_trans; [exact MF2|];
                  eapply ib_mframe_trans; [exact MF3 | exact MF5]|].
          exact CL.
        * rewrite (tab_it_bad w4 Bad).
          destruct (TBad Bad) as (R4 & M5 & MS4 & MF5 & HMb & HFb & HVb & G10).
          rewrite bset_w_twice in HMb. cbn [b_w bset_w] in HMb. unfold tab_badw2 in HMb, HVb.
          exists R4, M5.
          split; [exact (msteps_trans DPImg.psegs _ _ _ MS (msteps_trans DPImg.psegs _ _ _ MS2
                         (msteps_trans DPImg.psegs _ _ _ MS3 MS4)))|].
          split; [eapply ib_mframe_trans; [exact MF4|]; eapply ib_mframe_trans; [exact MF2|];
                  eapply ib_mframe_trans; [exact MF3 | exact MF5]|].
          split; [exact HMb|]. split; [exact HFb|]. split; [exact HVb|].
          rewrite G10. reflexivity.
      + (* in() asked from the order loop *)
        destruct OL as (R2 & M2 & MS2 & MF2 & HL).
        exists R2, M2. split; [exact (msteps_trans DPImg.psegs _ _ _ MS MS2)|].
        split; [eapply ib_mframe_trans; [exact MF4 | exact MF2]|]. exact HL.
  Qed.
End T14.
