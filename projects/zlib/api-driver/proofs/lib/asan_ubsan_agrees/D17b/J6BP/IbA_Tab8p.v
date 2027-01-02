(* ZIB_P, IbA_Tab8p (mmap-port): the P twin of              (       ): TABLE's zero fill over the walk's relation, on
   IbA_Tab4p's walks: from the order loop's exit (olx at tab_X, +0x478) to the CODES table's call site (ttr at tab_T,
   +0x4b4), against lenlens_while2. The C keeps the old have at state + 140 while it fills and stores 19 at the end;
   the model counts have up to 19. P's fill head (+0x490) has a2 = &order[j], a1 = j + 1, a4 = 19. *)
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
  IbA_Tab1p IbA_Tab2p IbA_Tab4p IbA_TabMp IbA_TabM2p IbA_TabM3p IbA_Tab6p IbA_Tab7p.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Strategy opaque [inflate_table].

Section Fill.
  Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.
  Variable v : ibcv.
  Hypothesis C : ibctx v.

  (* the registers and facts every point after the order loop keeps: hold, bits, have, put, left (IBVARS) and
     s0 = state + 160 *)
  (* zlib 1.4 (                 , STATEMENT EDITS in tkeep / zfr, read off inflateBack + 0x468 .. + 0x4d8; see
     IbA_Tab4p / Tab6p): put is in s10 (x26), left in s4 (x20); the sixth part of tkeep is s0 = state + 160, which
     the CODES call and the code-length loop read (1.3.1: in()'s descriptor in s9); the fill loop's bound is
     s9 = 19 (zfr; 1.3.1: a4 = 19) *)
  Definition tkeep (w : iw) (R : bvmap 5 word) : Prop :=
    let r := w_r w in
    getr R 18 = zw (ir_hold r) /\ getr R 22 = zw (ir_bits r) /\ getr R 21 = zw (ir_have r)
    /\ getr R 26 = zw (bc_W v + ir_put r) /\ getr R 20 = zw (ir_left r) /\ getr R 8 = zw (bc_S v + 160)
    /\ 0 <= ir_bits r < 64 /\ 0 <= ir_hold r < 2 ^ ir_bits r
    /\ (forall j, 0 <= j < ir_have r -> 0 <= arr_get (ic_input (w_c w)) (ir_next r + j) < 256).

  (** the fill loop's head (tab_Z, at have = j); state + 140 still holds the order loop's count nc *)
  Definition zfr (bx : ibst) (I0 : Z) (R : bvmap 5 word) (M : word -> option byte) (nc : Z) : Prop :=
    let s := w_s (b_w bx) in
    IBMEM v bx I0 M /\ IBFIX v R /\ tkeep (b_w bx) R
    /\ getr R 12 = zw (IB_ORDER + 2 * is_have s) /\ getr R 11 = zw (is_have s + 1) /\ getr R 25 = zw 19
    /\ cell DPImg.psegs M (bc_S v + 144) 4 (is_ncode s) /\ cell DPImg.psegs M (bc_S v + 148) 4 (is_nlen s)
    /\ cell DPImg.psegs M (bc_S v + 152) 4 (is_ndist s) /\ cell DPImg.psegs M (bc_S v + 156) 4 nc
    /\ 0 <= is_have s < 19 /\ lens7 s /\ arr_len (is_lens s) = 320.

  (** the CODES call site (tab_T): have = 19 everywhere *)
  Definition ttr (bx : ibst) (I0 : Z) (R : bvmap 5 word) (M : word -> option byte) : Prop :=
    let s := w_s (b_w bx) in
    IBMEM v bx I0 M /\ IBFIX v R /\ tkeep (b_w bx) R /\ tcells v s M /\ is_have s = 19 /\ lens7 s.

  (** one fill trip's store over the relation *)
  Lemma zf_mem : forall (bx : ibst) (I0 : Z) (M : word -> option byte) (w : iw),
    IBMEM v (bset_w bx w) I0 M -> 0 <= is_have (w_s w) < 19 ->
    IBMEM v (bset_w bx (ll2_w w)) I0
      (wbytes M (zw (bc_S v + arr_get order_a (is_have (w_s w)) * 2 ^ 1 + 168)) (Z_to_le_bytes 2 0)).
  Proof.
    intros bx I0 M w HM Hh.
    pose proof (ord_range _ Hh) as Ho.
    pose proof (ibmem_lensw v C (bset_w bx w) I0 M (arr_get order_a (is_have (w_s w))) 0 HM ltac:(lia) ltac:(lia)) as HM2.
    cbn [b_w bset_w] in HM2.
    replace (zw (bc_S v + arr_get order_a (is_have (w_s w)) * 2 ^ 1 + 168))
      with (zw (bc_S v + 168 + 2 * arr_get order_a (is_have (w_s w)))) by (f_equal; lia).
    pose proof (ibmem_same v (bset_w (bset_w bx w) (wset_s w (iset_lens (w_s w)
                  (arr_set (is_lens (w_s w)) (arr_get order_a (is_have (w_s w))) 0)))) I0 _ (ll2_w w) HM2) as HM3.
    cbn [b_w bset_w b_i b_o] in HM3. apply HM3; try reflexivity. repeat split.
  Qed.

  Lemma tkeep_ll2 : forall w R, tkeep w R -> tkeep (ll2_w w) R.
  Proof. intros w R H. exact H. Qed.

  (** the fill loop: from have = 19 - n to 19 *)
  Lemma tab_zloop : forall (n : nat) (bx : ibst) (I0 : Z) (R : bvmap 5 word) (M : word -> option byte) (nc : Z) (k : nat),
    zfr bx I0 R M nc -> is_have (w_s (b_w bx)) = 19 - Z.of_nat n -> (1 <= n)%nat -> (n <= k)%nat ->
    match lenlens_while2 k (b_w bx) with
    | ARun _ w1 => exists R1 M1, msteps DPImg.psegs (mkst R (zw tab_Z) M s6p_rom) (mkst R1 (zw tab_T) M1 s6p_rom)
        /\ ib_mframe v M M1 /\ ttr (bset_w bx w1) I0 R1 M1
    | _ => False
    end.
  Proof.
    induction n as [|n IH]; intros bx I0 R M nc k HZ Hh Hn Hk; [lia|].
    pose proof HZ as (HM & HF & HK & G12 & G11 & G14 & T128 & T132 & T136 & T140 & Hhh & HL7 & HLl).
    pose proof C as C'.
    destruct C' as [_ Csp _ CS _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ OS _ _ _ _ _ _ _ Sb].
    destruct Csp as (Csp1 & Csp2 & Csp3 & Csp4). destruct CS as (CS1 & CS2 & CS3).
    pose proof HM as HM'. destruct HM' as [Mrod _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ MmS _ _ _].
    pose proof HF as (F2 & F26 & F22 & F9 & F23 & F24 & F3 & F4).
    unfold IB_FRAME in *.
    assert (HMw : IBMEM v (bset_w bx (b_w bx)) I0 M) by (destruct bx; exact HM).
    set (w := b_w bx) in *. set (j := is_have (w_s w)) in *.
    destruct k as [|k]; [lia|].
    rewrite (ll2_trip0 k w ltac:(apply Z.ltb_lt; lia)).
    destruct (tab_zf_iter M R (bc_S v) j F26 F23 G12 G11 G14 ltac:(lia) ltac:(lia) CS3 ltac:(lia) OS Mrod
                ltac:(intros y Hy; apply MmS; lia) ltac:(intros y Hy; apply MmS; lia))
      as (R1 & pc & M1 & MS & Pz & Pt & R1_12 & R1_11 & FR1).
    pose proof (zf_mem bx I0 M w HMw ltac:(lia)) as HM1.
    assert (Hj1 : is_have (w_s (ll2_w w)) = j + 1) by (unfold ll2_w; cbn [w_s is_have iset_have]; apply wrap32_id; lia).
    destruct (lens7_ll2 w HLl ltac:(lia) HL7) as (HL7' & HLl').
    assert (HF1 : IBFIX v R1) by (unfold IBFIX; rewrite !FR1 by reflexivity; exact HF).
    assert (HK1 : tkeep (ll2_w w) R1).
    { destruct HK as (K18 & K21 & K20 & K27 & K19 & K25 & Kb & Kh & Kin).
      unfold tkeep. cbv zeta. cbn [ll2_w w_r w_c]. rewrite !FR1 by reflexivity.
      split; [exact K18|]. split; [exact K21|]. split; [exact K20|]. split; [exact K27|]. split; [exact K19|].
      split; [exact K25|]. split; [exact Kb|]. split; [exact Kh | exact Kin]. }
    set (Mz := wbytes M (zw (bc_S v + arr_get order_a j * 2 ^ 1 + 168)) (Z_to_le_bytes 2 0)) in *.
    assert (Ho : 0 <= arr_get order_a j < 19) by (apply ord_range; lia).
    assert (MFz : ib_mframe v M Mz)
      by (subst Mz; apply ib_mframe_w; rewrite ?length_Z_to_le_bytes; unfold IB_FRAME; lia).
    assert (Cz : forall a x, bc_S v + 144 <= a -> a + 4 <= bc_S v + 160 -> cell DPImg.psegs M a 4 x -> cell DPImg.psegs Mz a 4 x)
      by (intros a x H1 H2 Cx; subst Mz; apply cell_write_other; [exact Cx | ..]; rewrite ?length_Z_to_le_bytes; lia).
    destruct (Z_lt_le_dec (j + 1) 19) as [Lt|Ge].
    - (* back to the head *)
      destruct (Pz Lt) as (-> & ->).
      assert (HZ1 : zfr (bset_w bx (ll2_w w)) I0 R1 Mz nc).
      { unfold zfr. cbn [b_w bset_w]. rewrite Hj1.
        split; [exact HM1|]. split; [exact HF1|]. split; [exact HK1|].
        split; [rewrite R1_12; reflexivity|]. split; [rewrite R1_11; f_equal; lia|].
        split; [rewrite FR1 by reflexivity; exact G14|].
        split; [apply Cz; [lia | lia | exact T128]|]. split; [apply Cz; [lia | lia | exact T132]|].
        split; [apply Cz; [lia | lia | exact T136]|]. split; [apply Cz; [lia | lia | exact T140]|].
        split; [lia|]. split; [exact HL7' | exact HLl']. }
      specialize (IH (bset_w bx (ll2_w w)) I0 R1 Mz nc k HZ1 ltac:(cbn [b_w bset_w]; rewrite Hj1; lia) ltac:(lia)
                     ltac:(lia)).
      cbn [b_w bset_w] in IH.
      destruct (lenlens_while2 k (ll2_w w)) as [[] w2 | w2 | rc w2]; [| exact IH | exact IH].
      destruct IH as (R2 & M2 & MS2 & MF2 & HT2). exists R2, M2.
      split; [exact (msteps_trans DPImg.psegs _ _ _ MS MS2)|].
      split; [eapply ib_mframe_trans; [exact MFz | exact MF2]|]. exact HT2.
    - (* the last slot: have = 19 stored, on to the call *)
      assert (E19 : j + 1 = 19) by lia.
      destruct (Pt E19) as (-> & ->).
      assert (Ex : lenlens_while2 k (ll2_w w) = ARun tt (ll2_w w)).
      { destruct k as [|k]; [reflexivity|]. apply ll2_exit0. apply Z.ltb_ge. lia. }
      rewrite Ex. exists R1, (wbytes Mz (zw (bc_S v + 156)) (Z_to_le_bytes 4 19)). split; [exact MS|].
      split; [eapply ib_mframe_trans; [exact MFz | apply ib_mframe_w; rewrite ?length_Z_to_le_bytes; unfold IB_FRAME; lia]|].
      unfold ttr. cbn [b_w bset_w].
      split; [apply (ibmem_sfree v C); [exact HM1 | right; right; rewrite length_Z_to_le_bytes; lia]|].
      split; [exact HF1|]. split; [exact HK1|].
      split.
      { unfold tcells. cbn [ll2_w w_s is_ncode is_nlen is_ndist is_have iset_have iset_lens]. rewrite wrap32_id by lia.
        fold j. replace (j + 1) with 19 by lia.
        split; [apply cell_write_other; [apply Cz; [lia | lia | exact T128] | ..]; rewrite ?length_Z_to_le_bytes; lia|].
        split; [apply cell_write_other; [apply Cz; [lia | lia | exact T132] | ..]; rewrite ?length_Z_to_le_bytes; lia|].
        split; [apply cell_write_other; [apply Cz; [lia | lia | exact T136] | ..]; rewrite ?length_Z_to_le_bytes; lia|].
        apply cell_write_same; lia. }
      split; [rewrite Hj1; lia | exact HL7'].
  Qed.

  (** from the order loop's exit to the call site *)
  Lemma tab_fill : forall (bx : ibst) (I0 : Z) (R : bvmap 5 word) (M : word -> option byte),
    olx v bx I0 R M -> lens7 (w_s (b_w bx)) -> arr_len (is_lens (w_s (b_w bx))) = 320 ->
    match lenlens_while2 19 (b_w bx) with
    | ARun _ w1 => exists R1 M1, msteps DPImg.psegs (mkst R (zw tab_X) M s6p_rom) (mkst R1 (zw tab_T) M1 s6p_rom)
        /\ ib_mframe v M M1 /\ ttr (bset_w bx w1) I0 R1 M1
    | _ => False
    end.
  Proof.
    intros bx I0 R M (HM & HF & HV & HT & Eh & Hnc & G11 & G12 & (G8 & G25) & Hb & Hho & Hin) HL7 HLl.
    pose proof HV as (V18 & V21 & V20 & V27 & V19).
    destruct (Z.eq_dec (is_ncode (w_s (b_w bx))) 19) as [N19|N18].
    - (* have = 19 already *)
      rewrite Eh, N19 in G11.
      destruct (tab_zf_skip M R G11) as (R1 & MS & FR1).
      rewrite (ll2_exit0 18 (b_w bx) ltac:(apply Z.ltb_ge; lia)).
      exists R1, M. split; [exact MS|]. split; [apply ib_mframe_refl|].
      unfold ttr. cbn [b_w bset_w].
      split; [destruct bx; exact HM|]. split; [unfold IBFIX; rewrite !FR1 by reflexivity; exact HF|].
      split.
      { unfold tkeep. cbv zeta. rewrite !FR1 by reflexivity.
        split; [exact V18|]. split; [exact V21|]. split; [exact V20|]. split; [exact V27|]. split; [exact V19|].
        split; [exact G8|]. split; [exact Hb|]. split; [exact Hho | exact Hin]. }
      split; [exact HT|]. split; [lia | exact HL7].
    - (* the fill from have = ncode *)
      pose proof HT as (T128 & T132 & T136 & T140).
      destruct (tab_zf_start M R (is_ncode (w_s (b_w bx))) ltac:(rewrite <- Eh; exact G11) G12 ltac:(lia))
        as (R1 & MS & R1_12 & R1_11 & FR1).
      assert (HZ : zfr (bset_w bx (b_w bx)) I0 R1 M (is_ncode (w_s (b_w bx)))).
      { unfold zfr. cbn [b_w bset_w]. rewrite Eh.
        split; [destruct bx; exact HM|]. split; [unfold IBFIX; rewrite !FR1 by reflexivity; exact HF|].
        split.
        { unfold tkeep. cbv zeta. rewrite !FR1 by reflexivity.
          split; [exact V18|]. split; [exact V21|]. split; [exact V20|]. split; [exact V27|]. split; [exact V19|].
          split; [exact G8|]. split; [exact Hb|]. split; [exact Hho | exact Hin]. }
        split; [exact R1_12|]. split; [exact R1_11|]. split; [rewrite FR1 by reflexivity; exact G25|].
        split; [exact T128|]. split; [exact T132|]. split; [exact T136|]. split; [rewrite Eh in T140; exact T140|].
        split; [lia|]. split; [exact HL7 | exact HLl]. }
      pose proof (tab_zloop (Z.to_nat (19 - is_ncode (w_s (b_w bx)))) (bset_w bx (b_w bx)) I0 R1 M
                    (is_ncode (w_s (b_w bx))) 19 HZ ltac:(cbn [b_w bset_w]; lia) ltac:(lia) ltac:(lia)) as ZL.
      cbn [b_w bset_w] in ZL.
      destruct (lenlens_while2 19 (b_w bx)) as [[] w1 | w1 | rc w1]; [| exact ZL | exact ZL].
      destruct ZL as (R2 & M2 & MS2 & MF2 & HT2). exists R2, M2.
      split; [exact (msteps_trans DPImg.psegs _ _ _ MS MS2)|]. split; [exact MF2|].
      destruct bx; exact HT2.
  Qed.
End Fill.

(** NEEDBITS(3) that runs takes nothing or one byte *)
Lemma needbits3_run_inv : forall w w', 0 <= ir_bits (w_r w) -> NEEDBITS 3 w = ARun tt w' -> w' = w \/ w' = pull1 w.
Proof.
  intros w w' Hb HN.
  destruct (Z_lt_le_dec (ir_bits (w_r w)) 3) as [B|B].
  - destruct (Z.eq_dec (ir_have (w_r w)) 0) as [H0|H1].
    + rewrite (tb_needbits3_leave w ltac:(lia) H0) in HN. discriminate HN.
    + rewrite (tb_needbits3_pull w ltac:(lia) H1) in HN. injection HN as <-. right; reflexivity.
  - rewrite (tb_needbits3_noop w B) in HN. injection HN as <-. left; reflexivity.
Qed.
Lemma needbits3_not_ret : forall w rc w', 0 <= ir_bits (w_r w) -> NEEDBITS 3 w <> ARet rc w'.
Proof.
  intros w rc w' Hb HN.
  destruct (Z_lt_le_dec (ir_bits (w_r w)) 3) as [B|B].
  - destruct (Z.eq_dec (ir_have (w_r w)) 0) as [H0|H1].
    + rewrite (tb_needbits3_leave w ltac:(lia) H0) in HN. discriminate HN.
    + rewrite (tb_needbits3_pull w ltac:(lia) H1) in HN. discriminate HN.
  - rewrite (tb_needbits3_noop w B) in HN. discriminate HN.
Qed.

(** the order loop keeps the code lengths 3-bit (model only) *)
Lemma ll1_lens7 : forall (k : nat) (w w1 : iw),
  lenlens_while1 k w = ARun tt w1 -> lens7 (w_s w) -> arr_len (is_lens (w_s w)) = 320 ->
  0 <= is_have (w_s w) -> is_ncode (w_s w) <= 19 -> 0 <= ir_bits (w_r w) ->
  lens7 (w_s w1) /\ arr_len (is_lens (w_s w1)) = 320 /\ is_ncode (w_s w1) = is_ncode (w_s w).
Proof.
  induction k as [|k IH]; intros w w1 HR HL HLl Hh Hnc Hb.
  { rewrite ll1_zero in HR. injection HR as <-. auto. }
  destruct (is_have (w_s w) <? is_ncode (w_s w)) eqn:Hlt.
  - destruct (NEEDBITS 3 w) as [[] w'| w' | rc w'] eqn:HN.
    + rewrite (ll1_trip0 k w w' Hlt HN) in HR.
      assert (Es : w_s w' = w_s w) by (destruct (needbits3_run_inv w w' Hb HN) as [-> | ->]; reflexivity).
      assert (Hh' : 0 <= is_have (w_s w') < 19) by (rewrite Es; apply Z.ltb_lt in Hlt; lia).
      destruct (lens7_ll1 w' ltac:(rewrite Es; exact HLl) Hh' ltac:(rewrite Es; exact HL)) as (HL' & HLl').
      destruct (IH (ll1_w w') w1 HR HL' HLl' ltac:(unfold ll1_w; cbn [w_s is_have iset_have]; rewrite wrap32_mod;
                    pose proof (Z.mod_pos_bound (is_have (w_s w') + 1) (2 ^ 32) ltac:(lia)); lia)
                  ltac:(change (is_ncode (w_s (ll1_w w'))) with (is_ncode (w_s w')); rewrite Es; exact Hnc)
                  ltac:(unfold ll1_w; cbn [w_r ir_bits irset_bits irset_hold]; rewrite wrap32_mod;
                        pose proof (Z.mod_pos_bound (ir_bits (w_r w') - 3) (2 ^ 32) ltac:(lia)); lia))
        as (P1 & P2 & P3).
      split; [exact P1|]. split; [exact P2|]. rewrite P3. change (is_ncode (w_s (ll1_w w'))) with (is_ncode (w_s w')).
      rewrite Es. reflexivity.
    + rewrite (ll1_leave0 k w w' Hlt HN) in HR. discriminate HR.
    + exfalso. exact (needbits3_not_ret w rc w' Hb HN).
  - rewrite (ll1_exit0 k w Hlt) in HR. injection HR as <-. auto.
Qed.
