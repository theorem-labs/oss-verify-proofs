(* E24b, IbA_Tab8 (       ): TABLE's zero fill over the walk's relation: from the order loop's exit (olx at tab_X)
   to the CODES table's call site (ttr at tab_T), against lenlens_while2. The C keeps the old have at state + 140
   while it fills and stores 19 at the end; the model counts have up to 19. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState Inftrees InflateFast InflateArms InfBack.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6U Require Import Segs6u.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.J6S Require Import InflMem.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6U Require Import InflRod6.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6B Require Import IbCtx6 IbLib6 IbPull6 IbMem6 IbMem7 IbA_Type
  IbA_Tab1 IbA_Tab2 IbA_Tab4 IbA_TabM IbA_TabM2 IbA_TabM3 IbA_Tab6 IbA_Tab7.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Strategy opaque [inflate_table].

Section Fill.
  Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.PropExec.FPState}.
  Variable v : ibcv.
  Hypothesis C : ibctx v.

  (* the registers and facts every point after the order loop keeps: hold, bits, the input count in s2, put, left *)
  Definition tkeep (w : iw) (R : bvmap 5 word) : Prop :=
    let r := w_r w in
    getr R 8 = zw (ir_hold r) /\ getr R 25 = zw (ir_bits r) /\ getr R 18 = zw (ir_have r)
    /\ getr R 24 = zw (bc_W v + ir_put r) /\ getr R 20 = zw (ir_left r)
    /\ 0 <= ir_bits r < 64 /\ 0 <= ir_hold r < 2 ^ ir_bits r
    /\ (forall j, 0 <= j < ir_have r -> 0 <= arr_get (ic_input (w_c w)) (ir_next r + j) < 256).

  (** the fill loop's head (tab_Z, at have = j); state + 140 still holds the order loop's count nc *)
  Definition zfr (bx : ibst) (I0 : Z) (R : bvmap 5 word) (M : word -> option byte) (nc : Z) : Prop :=
    let s := w_s (b_w bx) in
    IBMEM v bx I0 M /\ IBFIX v R /\ tkeep (b_w bx) R
    /\ getr R 13 = zw (2 * is_have s) /\ getr R 14 = zw (IB_ORDER + 2 * is_have s) /\ getr R 12 = zw (- (IB_ORDER + 1))
    /\ cell s6u_segs M (bc_S v + 144) 4 (is_ncode s) /\ cell s6u_segs M (bc_S v + 148) 4 (is_nlen s)
    /\ cell s6u_segs M (bc_S v + 152) 4 (is_ndist s) /\ cell s6u_segs M (bc_S v + 156) 4 nc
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
    | ARun _ w1 => exists R1 M1, msteps s6u_segs (mkst R (zw tab_Z) M s6u_rom) (mkst R1 (zw tab_T) M1 s6u_rom)
        /\ ib_mframe v M M1 /\ ttr (bset_w bx w1) I0 R1 M1
    | _ => False
    end.
  Proof.
    induction n as [|n IH]; intros bx I0 R M nc k HZ Hh Hn Hk; [lia|].
    pose proof HZ as (HM & HF & HK & G13 & G14 & G12 & T128 & T132 & T136 & T140 & Hhh & HL7 & HLl).
    pose proof C as C'.
    destruct C' as [_ Csp _ CS _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ OS _ _ _ _ _ _ _ Sb].
    destruct Csp as (Csp1 & Csp2 & Csp3 & Csp4). destruct CS as (CS1 & CS2 & CS3).
    pose proof HM as HM'. destruct HM' as [Mrod _ _ _ _ _ _ _ _ _ _ _ _ _ Mfr _ _ MmS _ _ _].
    destruct Mfr as (_ & _ & _ & _ & _ & _ & _ & _ & F128 & F120 & _).
    pose proof HF as (F2 & F26 & F21 & F9 & F3 & F4).
    unfold IB_FRAME in *.
    assert (HMw : IBMEM v (bset_w bx (b_w bx)) I0 M) by (destruct bx; exact HM).
    set (w := b_w bx) in *. set (j := is_have (w_s w)) in *.
    pose proof (cell_neg8 M _ (bc_S v + 169) F120 ltac:(lia)) as C120.
    destruct k as [|k]; [lia|].
    rewrite (ll2_trip0 k w ltac:(apply Z.ltb_lt; lia)).
    destruct (tab_zf_iter M R (bc_sp v - 256) (bc_S v) j F2 F26 G13 G14 G12 ltac:(lia)
                ltac:(rewrite Zminus_mod, Csp3; reflexivity) ltac:(lia) ltac:(lia) CS3 ltac:(lia) ltac:(left; lia) OS
                ltac:(lia) Mrod C120 F128 ltac:(intros y Hy; apply MmS; lia) ltac:(intros y Hy; apply MmS; lia))
      as (R1 & pc & M1 & MS & Pz & Pt & R1_13 & R1_14 & FR1).
    pose proof (zf_mem bx I0 M w HMw ltac:(lia)) as HM1.
    assert (Hj1 : is_have (w_s (ll2_w w)) = j + 1) by (unfold ll2_w; cbn [w_s is_have iset_have]; apply wrap32_id; lia).
    destruct (lens7_ll2 w HLl ltac:(lia) HL7) as (HL7' & HLl').
    assert (HF1 : IBFIX v R1) by (unfold IBFIX; rewrite !FR1 by reflexivity; exact HF).
    assert (HK1 : tkeep (ll2_w w) R1).
    { destruct HK as (K8 & K24 & K18 & K27 & K19 & Kb & Kh & Kin).
      unfold tkeep. cbv zeta. cbn [ll2_w w_r w_c]. rewrite !FR1 by reflexivity.
      split; [exact K8|]. split; [exact K24|]. split; [exact K18|]. split; [exact K27|]. split; [exact K19|].
      split; [exact Kb|]. split; [exact Kh | exact Kin]. }
    set (Mz := wbytes M (zw (bc_S v + arr_get order_a j * 2 ^ 1 + 168)) (Z_to_le_bytes 2 0)) in *.
    assert (Ho : 0 <= arr_get order_a j < 19) by (apply ord_range; lia).
    assert (MFz : ib_mframe v M Mz)
      by (subst Mz; apply ib_mframe_w; rewrite ?length_Z_to_le_bytes; unfold IB_FRAME; lia).
    assert (Cz : forall a x, bc_S v + 144 <= a -> a + 4 <= bc_S v + 160 -> cell s6u_segs M a 4 x -> cell s6u_segs Mz a 4 x)
      by (intros a x H1 H2 Cx; subst Mz; apply cell_write_other; [exact Cx | ..]; rewrite ?length_Z_to_le_bytes; lia).
    destruct (Z_lt_le_dec (j + 1) 19) as [Lt|Ge].
    - (* back to the head *)
      destruct (Pz Lt) as (-> & ->).
      assert (HZ1 : zfr (bset_w bx (ll2_w w)) I0 R1 Mz nc).
      { unfold zfr. cbn [b_w bset_w]. rewrite Hj1.
        split; [exact HM1|]. split; [exact HF1|]. split; [exact HK1|].
        split; [rewrite R1_13; reflexivity|]. split; [rewrite R1_14; reflexivity|].
        split; [rewrite FR1 by reflexivity; exact G12|].
        split; [apply Cz; [lia | lia | exact T128]|]. split; [apply Cz; [lia | lia | exact T132]|].
        split; [apply Cz; [lia | lia | exact T136]|]. split; [apply Cz; [lia | lia | exact T140]|].
        split; [lia|]. split; [exact HL7' | exact HLl']. }
      specialize (IH (bset_w bx (ll2_w w)) I0 R1 Mz nc k HZ1 ltac:(cbn [b_w bset_w]; rewrite Hj1; lia) ltac:(lia)
                     ltac:(lia)).
      cbn [b_w bset_w] in IH.
      destruct (lenlens_while2 k (ll2_w w)) as [[] w2 | w2 | rc w2]; [| exact IH | exact IH].
      destruct IH as (R2 & M2 & MS2 & MF2 & HT2). exists R2, M2.
      split; [exact (msteps_trans s6u_segs _ _ _ MS MS2)|].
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
    | ARun _ w1 => exists R1 M1, msteps s6u_segs (mkst R (zw tab_X) M s6u_rom) (mkst R1 (zw tab_T) M1 s6u_rom)
        /\ ib_mframe v M M1 /\ ttr (bset_w bx w1) I0 R1 M1
    | _ => False
    end.
  Proof.
    intros bx I0 R M (HM & HF & HV & HT & Eh & Hnc & G13 & G11 & G12 & G14 & Hb & Hho & Hin) HL7 HLl.
    pose proof HV as (V8 & V24 & V10 & V27 & V19).
    pose proof HM as HM'. destruct HM' as [_ _ _ _ _ _ _ _ _ (Hv0 & Hv1) _ _ _ _ _ _ _ _ _ _ _].
    pose proof C as C'.
    destruct C' as [_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ CI _ _ _ _ _ _ _ _ _ NI _ _ _ _ _ _].
    destruct CI as (CI1 & CI2 & CI3). destruct NI as (NI1 & NI2 & NI3 & NI4).
    assert (Hhv : 0 <= ir_have (w_r (b_w bx)) < 2 ^ 31) by (destruct Hv1 as [H0|[Hr|Hr]]; lia).
    destruct (Z.eq_dec (is_ncode (w_s (b_w bx))) 19) as [N19|N18].
    - (* have = 19 already *)
      rewrite Eh, N19 in G13.
      destruct (tab_zf_skip M R (ir_have (w_r (b_w bx))) G13 V10 Hhv) as (R1 & MS & R1_18 & FR1).
      rewrite (ll2_exit0 18 (b_w bx) ltac:(apply Z.ltb_ge; lia)).
      exists R1, M. split; [exact MS|]. split; [apply ib_mframe_refl|].
      unfold ttr. cbn [b_w bset_w].
      split; [destruct bx; exact HM|]. split; [unfold IBFIX; rewrite !FR1 by reflexivity; exact HF|].
      split.
      { unfold tkeep. cbv zeta. rewrite (FR1 (8%bv : reg) eq_refl), (FR1 (25%bv : reg) eq_refl), (FR1 (24%bv : reg) eq_refl), (FR1 (20%bv : reg) eq_refl).
        split; [exact V8|]. split; [exact V24|]. split; [exact R1_18|]. split; [exact V27|]. split; [exact V19|].
        split; [exact Hb|]. split; [exact Hho | exact Hin]. }
      split; [exact HT|]. split; [lia | exact HL7].
    - (* the fill from have = ncode *)
      pose proof HT as (T128 & T132 & T136 & T140).
      destruct (tab_zf_start M R (is_ncode (w_s (b_w bx))) (ir_have (w_r (b_w bx))) ltac:(rewrite <- Eh; exact G13) V10 G14
                  ltac:(rewrite <- Eh; exact G11) ltac:(lia) Hhv)
        as (R1 & MS & R1_18 & R1_13 & R1_14 & FR1).
      assert (HZ : zfr (bset_w bx (b_w bx)) I0 R1 M (is_ncode (w_s (b_w bx)))).
      { unfold zfr. cbn [b_w bset_w]. rewrite Eh.
        split; [destruct bx; exact HM|]. split; [unfold IBFIX; rewrite !FR1 by reflexivity; exact HF|].
        split.
        { unfold tkeep. cbv zeta. rewrite (FR1 (8%bv : reg) eq_refl), (FR1 (25%bv : reg) eq_refl), (FR1 (24%bv : reg) eq_refl), (FR1 (20%bv : reg) eq_refl).
          split; [exact V8|]. split; [exact V24|]. split; [exact R1_18|]. split; [exact V27|]. split; [exact V19|].
          split; [exact Hb|]. split; [exact Hho | exact Hin]. }
        split; [exact R1_13|]. split; [exact R1_14|]. split; [rewrite FR1 by reflexivity; exact G12|].
        split; [exact T128|]. split; [exact T132|]. split; [exact T136|]. split; [rewrite Eh in T140; exact T140|].
        split; [lia|]. split; [exact HL7 | exact HLl]. }
      pose proof (tab_zloop (Z.to_nat (19 - is_ncode (w_s (b_w bx)))) (bset_w bx (b_w bx)) I0 R1 M
                    (is_ncode (w_s (b_w bx))) 19 HZ ltac:(cbn [b_w bset_w]; lia) ltac:(lia) ltac:(lia)) as ZL.
      cbn [b_w bset_w] in ZL.
      destruct (lenlens_while2 19 (b_w bx)) as [[] w1 | w1 | rc w1]; [| exact ZL | exact ZL].
      destruct ZL as (R2 & M2 & MS2 & MF2 & HT2). exists R2, M2.
      split; [exact (msteps_trans s6u_segs _ _ _ MS MS2)|]. split; [exact MF2|].
      destruct bx; exact HT2.
  Qed.
End Fill.

(** NEEDBITS(3) that runs takes nothing or one byte *)
Lemma needbits3_run_inv : forall w w', 0 <= ir_bits (w_r w) -> NEEDBITS 3 w = ARun tt w' -> w' = w \/ w' = pull1 w.
Proof.
  intros w w' Hb HN.
  destruct (Z_lt_le_dec (ir_bits (w_r w)) 3) as [B|B].
  - destruct (Z.eq_dec (ir_have (w_r w)) 0) as [H0|H1].
    + rewrite (needbits3_leave w ltac:(lia) H0) in HN. discriminate HN.
    + rewrite (needbits3_pull w ltac:(lia) H1) in HN. injection HN as <-. right; reflexivity.
  - rewrite (needbits3_noop w B) in HN. injection HN as <-. left; reflexivity.
Qed.
Lemma needbits3_not_ret : forall w rc w', 0 <= ir_bits (w_r w) -> NEEDBITS 3 w <> ARet rc w'.
Proof.
  intros w rc w' Hb HN.
  destruct (Z_lt_le_dec (ir_bits (w_r w)) 3) as [B|B].
  - destruct (Z.eq_dec (ir_have (w_r w)) 0) as [H0|H1].
    + rewrite (needbits3_leave w ltac:(lia) H0) in HN. discriminate HN.
    + rewrite (needbits3_pull w ltac:(lia) H1) in HN. discriminate HN.
  - rewrite (needbits3_noop w B) in HN. discriminate HN.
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
