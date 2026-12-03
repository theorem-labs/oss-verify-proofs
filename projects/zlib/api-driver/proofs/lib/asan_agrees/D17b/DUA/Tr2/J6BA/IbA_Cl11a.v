(* ZIB_A, arm group TABLE (       ,           ): the ASan twin of                 CODELENS's repeat fill over the
   relation (cl_fill_rel), on IbA_Cl6d's fill walks: the fill loop at cl_FH (a3 = the slot, a2 = the count left, a1 =
   len) writes lens[have .. have + copy) = len one trip at a time (fillL), and its last trip stores have + copy to
   state + 140 and goes to the loop's check cl_J. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbFp6a IbA_TabFp.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState Inftrees InftreesCoverage InflateFast InflateArms InfBack InflateGarbBase InflateInv InflateInvTab InfBackClinv.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require DAImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Segs6a ShadowE1 ShadowSym.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.J6S Require Import InflMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require ZArmsGen.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require IbA_Sto6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbCtx6a IbLib6a IbMem6a IbPull6a IbIn6a IbA_Tab0a IbA_Tab1a IbA_Tab3a IbA_Tab6a IbA_Tab8a IbA_Tab9a IbA_Tab11a IbA_Tab13a IbA_Tab16a IbA_Cl1a IbA_Cl1b IbA_Cl2a IbA_Cl6a IbA_Cl6d IbA_ClMa IbA_Cl9a IbA_Cl10a.
Import ListNotations.
Local Open Scope Z_scope.
#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Lemma fillL_snoc : forall (j : nat) (L : arr) (h v : Z),
  fillL L h (S j) v = arr_set (fillL L h j v) (h + Z.of_nat j) (wrap16 v).
Proof.
  induction j as [|j IH]; intros L h v.
  - cbn [fillL]. f_equal. lia.
  - change (fillL L h (S (S j)) v) with (fillL (arr_set L h (wrap16 v)) (h + 1) (S j) v).
    rewrite IH. cbn [fillL]. f_equal. lia.
Qed.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

Section ClFill.
  Variable v : ibcv.
  Hypothesis C : ibctx v.
  Variable RNG : footprint.
  Hypothesis FP : IBFP v RNG.
  Variable HP : (word -> option byte) -> Prop.
  Hypothesis HP_mf : forall M M', HP M -> ib_mframe v M M' -> HP M'.
  Local Abbreviation FA := (fa_of (bc_sp v)).
  Local Abbreviation S := (bc_S v).
  Local Abbreviation CP := (bc_CP v).
  Local Abbreviation NF := (bc_NF v).

  (** what the repeat path keeps for cle besides the state's cells (registers, frame, the relation's other cells) *)
  Definition clk (w3 : iw) (R : bvmap 5 word) (M : word -> option byte) : Prop :=
    let s3 := w_s w3 in
    IBFIX v R /\ IBVARS3 w3 R /\ tkeep v w3 R M /\ tfr2 v M
    /\ getr R 20 = zw ((S + 148) / 2 ^ 3 + 2147450880) /\ getr R 26 = zw (bc_ZP v)
    (* zlib 1.4 (                       ): s8 = &codes from the trip's end on (`ld s8,80(s1)` before the check);
       cl_E stores it to next and lencode *)
    /\ getr R 24 = zw (S + 1384)
    /\ cell s6a_segs M (S + 120) 8 (S + 1384) /\ cell s6a_segs M (S + 136) 4 (is_lenbits s3)
    /\ cell s6a_segs M (S + 160) 8 (S + 1384 + 4 * is_next s3).

  (** the fill loop's head after j trips, c to go *)
  Definition flr (bx : ibst) (I0 : Z) (R : bvmap 5 word) (M : word -> option byte) (w3 : iw) (len : Z)
             (j c : nat) : Prop :=
    let s3 := w_s w3 in let h := is_have s3 in
    IBMEM v (bset_w bx (wset_s w3 (iset_lens s3 (fillL (is_lens s3) h j len)))) I0 M /\ HP M /\ clk w3 R M
    /\ tcells v s3 M
    /\ getr R 13 = zw (h + Z.of_nat j) /\ getr R 12 = zw (Z.of_nat c) /\ getr R 11 = zw len
    /\ 0 <= len < 65536 /\ 0 <= h /\ h + Z.of_nat j + Z.of_nat c <= is_nlen s3 + is_ndist s3
    /\ is_nlen s3 + is_ndist s3 <= 316 /\ (1 <= c <= 138)%nat.

  (* clk across a store into the state block's lens[] (S + 168 + 2 i, 2 bytes) or have (S + 156, 4 bytes) *)
  Lemma clk_w : forall (w3 : iw) (R : bvmap 5 word) (M : word -> option byte) (a : Z) (bs : list byte),
    clk w3 R M -> S + 156 <= a -> a + Z.of_nat (length bs) <= S + 808 ->
    (a + Z.of_nat (length bs) <= S + 160 \/ S + 168 <= a) -> clk w3 R (wbytes M (zw a) bs).
  Proof.
    intros w3 R M a bs (HF & HV & TK & T2 & G19 & G25 & G24 & C104 & C120 & C144) H1 H2 H3.
    pose proof (bx_sp v C) as (Csp1 & Csp2 & Csp3 & Csp4). pose proof (bx_S v C) as (CS1 & CS2 & CS3).
    pose proof (bx_am v C) as (Am_C & Am_F & Am_N & Am_Z & Am_S & _).
    pose proof (fa_of_bounds (bc_sp v)) as (Fa1 & Fa2). unfold IB_SAVE in *.
    assert (S47 : S + 7176 <= 2 ^ 47) by (clear - Am_S; unfold amem_rng, SHB, HIGHMEM_LO in Am_S; lia).
    assert (DS : S + 7176 <= FA \/ FA + 472 <= S).
    { assert (P : forall x, S <= x < S + 7176 -> ~ (FA <= x < FA + (bc_sp v - FA))).
      { intros x Hx. pose proof (proj1 (proj2 (bx_d_sS v C x Hx))) as H. lia. }
      pose proof (ptw_iv S 7176 FA (bc_sp v - FA) ltac:(lia) ltac:(lia) P). lia. }
    destruct TK as (T22 & CL & TF & Hlf & CPt & Hb & Hh & Hin). destruct T2 as (B8 & B344 & B336).
    unfold clk. split; [exact HF|]. split; [exact HV|].
    split.
    { unfold tkeep. split; [exact T22|].
      split; [apply cell_write_other; [exact CL | ..]; tb_zl|]. split; [apply tfr_w; [exact C | exact TF | ..]; tb_zl|].
      split; [exact Hlf|]. split; [apply cell_write_other; [exact CPt | ..]; tb_zl|].
      split; [exact Hb|]. split; [exact Hh | exact Hin]. }
    split.
    { unfold tfr2. split; [apply cell_write_other; [exact B8 | ..]; tb_zl|].
      split; [apply cell_write_other; [exact B344 | ..]; tb_zl | apply cell_write_other; [exact B336 | ..]; tb_zl]. }
    split; [exact G19|]. split; [exact G25|]. split; [exact G24|].
    split; [apply cell_write_other; [exact C104 | ..]; tb_zl|].
    split; [apply cell_write_other; [exact C120 | ..]; tb_zl | apply cell_write_other; [exact C144 | ..]; tb_zl].
  Qed.

  (* clk across a register change that keeps IBFIX's, IBVARS's, tkeep's and the relation's registers *)
  Lemma clk_keep : forall (w3 : iw) (R R' : bvmap 5 word) (M : word -> option byte),
    clk w3 R M -> (forall q, reg_in q [10; 11; 12; 13; 14; 15; 16; 17]%bv = false -> getr R' q = getr R q) ->
    clk w3 R' M.
  Proof.
    intros w3 R R' M (HF & HV & TK & T2 & G19 & G25 & G24 & C104 & C120 & C144) K.
    unfold clk. split; [unfold IBFIX; clA_keepr; exact HF|]. split; [unfold IBVARS3; clA_keepr; exact HV|].
    split; [unfold tkeep; cbv zeta; clA_keepr; exact TK|]. split; [exact T2|].
    split; [clA_keepr; exact G19|]. split; [clA_keepr; exact G25|]. split; [clA_keepr; exact G24|]. auto.
  Qed.

  Lemma cl_fill_rel : forall (c : nat) (j : nat) (bx : ibst) (I0 : Z) (R : bvmap 5 word) (M : word -> option byte)
                             (w3 : iw) (len : Z),
    flr bx I0 R M w3 len j c ->
    let s3 := w_s w3 in let h := is_have s3 in
    let s4 := iset_have (iset_lens s3 (fillL (is_lens s3) h (j + c) len)) (h + Z.of_nat (j + c)) in
    exists R1 M1, mstepsF s6a_segs RNG (mkst R (zw cl_FH) M s6a_rom) (mkst R1 (zw cl_J) M1 s6a_rom)
      /\ ib_mframe v M M1 /\ IBMEM v (bset_w bx (wset_s w3 s4)) I0 M1 /\ HP M1 /\ clk w3 R1 M1 /\ tcells v s4 M1.
  Proof.
    fp_ctx v C RNG FP.
    induction c as [|c IH]; intros j bx I0 R M w3 len HL; cbv zeta.
    { destruct HL as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hc). lia. }
    pose proof HL as (HM & HPM & HK & TC & G13 & G12 & G11 & Hl & Hh0 & Hhc & Hnn & Hc).
    pose proof (bx_sp v C) as (Csp1 & Csp2 & Csp3 & Csp4). pose proof (bx_S v C) as (CS1 & CS2 & CS3).
    pose proof (bx_am v C) as (Am_C & Am_F & Am_N & Am_Z & Am_S & _).
    pose proof (fa_of_bounds (bc_sp v)) as (Fa1 & Fa2). unfold IB_SAVE in *.
    assert (S47 : S + 7176 <= 2 ^ 47) by (clear - Am_S; unfold amem_rng, SHB, HIGHMEM_LO in Am_S; lia).
    assert (DS : S + 7176 <= FA \/ FA + 472 <= S).
    { assert (P : forall x, S <= x < S + 7176 -> ~ (FA <= x < FA + (bc_sp v - FA))).
      { intros x Hx. pose proof (proj1 (proj2 (bx_d_sS v C x Hx))) as H. lia. }
      pose proof (ptw_iv S 7176 FA (bc_sp v - FA) ltac:(lia) ltac:(lia) P). lia. }
    pose proof (bm_fr _ _ _ _ HM) as Hfr. pose proof (bm_sh _ _ _ _ HM) as (_ & _ & ZS & _).
    assert (C440 : cell s6a_segs M (FA + 440) 8 (S + 168)) by tb_fs.
    assert (WS : forall x : word, S + 156 <= bv_unsigned x < S + 160 -> M x <> None)
      by (intros y Hy; apply (bm_map_S _ _ _ _ HM); lia).
    assert (WL : forall x : word, S + 168 <= bv_unsigned x < S + 808 -> M x <> None)
      by (intros y Hy; apply (bm_map_S _ _ _ _ HM); lia).
    pose proof HK as (HF & HV & TK & T2 & G19 & G25 & C104 & C120 & C144).
    pose proof HF as (F2 & F8 & F9 & F23 & F24 & F3 & F4 & F20).
    pose proof TK as (T22 & CL & TF & Hlf & CPt & Hb & Hh & Hin).
    assert (C384 : cell s6a_segs M (FA + 384) 8 (S + 156)) by tb_fs.
    assert (HFA : 0 < FA < 2 ^ 59) by lia. assert (HS : 0 < S < 2 ^ 47) by lia.
    assert (HFN : 472 <= bc_sp v - FA) by lia.
    set (s3 := w_s w3) in *. set (h := is_have s3) in *. set (L := is_lens s3) in *.
    set (i := h + Z.of_nat j) in *.
    assert (Hi : 0 <= i < 316) by lia.
    set (bxj := bset_w bx (wset_s w3 (iset_lens s3 (fillL L h j len)))) in *.
    (* lens[i] = len *)
    pose proof (ibmem_sf v _ _ _ HM) as SF0. cbn [b_w bset_w w_s wset_s] in SF0.
    pose proof (sf_lens v C (iset_lens s3 (fillL L h j len)) M i len SF0 ltac:(lia) ltac:(lia)) as SF1.
    assert (E1 : iset_lens (iset_lens s3 (fillL L h j len)) (arr_set (is_lens (iset_lens s3 (fillL L h j len))) i len)
                 = iset_lens s3 (fillL L h (Datatypes.S j) len)).
    { cbn [is_lens iset_lens]. rewrite fillL_snoc. rewrite wrap16_id by lia. reflexivity. }
    rewrite E1 in SF1.
    pose proof (ibmem_sw1 v C bxj (wset_s w3 (iset_lens s3 (fillL L h (Datatypes.S j) len))) I0 M
                  (S + 168 + 2 * i) (Z_to_le_bytes 2 len) HM ltac:(lia) ltac:(tb_len) SF1
                  eq_refl eq_refl eq_refl eq_refl) as HM1.
    subst bxj. rewrite bset_w_twice in HM1.
    set (M1 := wbytes M (zw (S + 168 + 2 * i)) (Z_to_le_bytes 2 len)) in *.
    assert (MF1 : ib_mframe v M M1) by (subst M1; clA_mfr 3).
    assert (HK1 : clk w3 R M1) by (subst M1; apply clk_w; [exact HK | lia | tb_len | right; lia]).
    assert (TC1 : tcells v s3 M1).
    { destruct TC as (A128 & A132 & A136 & A140). unfold tcells. subst M1.
      split; [apply cell_write_other; [exact A128 | ..]; tb_len|].
      split; [apply cell_write_other; [exact A132 | ..]; tb_len|].
      split; [apply cell_write_other; [exact A136 | ..]; tb_len | apply cell_write_other; [exact A140 | ..]; tb_len]. }
    destruct c as [|c'].
    - (* the last trip: lens[i] = len, then have = i + 1 *)
      pose proof (cl_fill_last M R FA S) as W. clA_feed W. specialize (W i len). clA_feed W.
      destruct W as (R1 & MS & FR1).
      replace (S + 168 + i * 2 ^ 1) with (S + 168 + 2 * i) in MS by lia. fold M1 in MS.
      assert (MF2 : ib_mframe v M (wbytes M1 (zw (S + 156)) (Z_to_le_bytes 4 (i + 1))))
        by (eapply (ib_mframe_trans v); [exact MF1 | clA_mfr 3]).
      exists R1, (wbytes M1 (zw (S + 156)) (Z_to_le_bytes 4 (i + 1))).
      split; [exact MS|].
      split; [exact MF2|].
      pose proof (ibmem_sfree_a v C _ I0 M1 (S + 156) (Z_to_le_bytes 4 (i + 1)) HM1 ltac:(lia) ltac:(tb_len)) as HM2.
      assert (Es4 : iset_have (iset_lens s3 (fillL L h (j + 1) len)) (h + Z.of_nat (j + 1))
                    = iset_have (iset_lens s3 (fillL L h (Datatypes.S j) len)) (i + 1)).
      { replace (j + 1)%nat with (Datatypes.S j) by lia. f_equal. unfold i. lia. }
      rewrite Es4.
      split.
      { pose proof (ibmem_sw1 v C (bset_w bx (wset_s w3 (iset_lens s3 (fillL L h (Datatypes.S j) len))))
                      (wset_s w3 (iset_have (iset_lens s3 (fillL L h (Datatypes.S j) len)) (i + 1))) I0 M1
                      (S + 156) (Z_to_le_bytes 4 (i + 1)) HM1 ltac:(lia) ltac:(tb_len)) as P.
        rewrite bset_w_twice in P. apply P; try reflexivity.
        pose proof (ibmem_sf v _ _ _ HM2) as SF2. cbn [b_w bset_w w_s wset_s] in SF2. exact SF2. }
      split; [exact (HP_mf M _ HPM MF2)|].
      split; [apply clk_w; [apply (clk_keep w3 R R1 M1 HK1); intros q Hq; apply FR1; eapply reg_in_sub; [| exact Hq];
                            reflexivity | lia | tb_len | left; tb_len]|].
      destruct TC1 as (A128 & A132 & A136 & A140). unfold tcells. cbn [is_ncode is_nlen is_ndist is_have iset_have iset_lens].
      fold s3.
      split; [apply cell_write_other; [exact A128 | ..]; tb_len|].
      split; [apply cell_write_other; [exact A132 | ..]; tb_len|].
      split; [apply cell_write_other; [exact A136 | ..]; tb_len | apply cell_write_same; tb_zl].
    - (* more to come *)
      pose proof (cl_fill_more M R FA S) as W. clA_feed W. specialize (W i (Z.of_nat (Datatypes.S (Datatypes.S c'))) len).
      clA_feed W.
      destruct W as (R1 & MS & R1_13 & R1_12 & FR1).
      replace (S + 168 + i * 2 ^ 1) with (S + 168 + 2 * i) in MS by lia. fold M1 in MS.
      assert (HL1 : flr bx I0 R1 M1 w3 len (Datatypes.S j) (Datatypes.S c')).
      { unfold flr. fold s3 h L.
        split; [exact HM1|]. split; [exact (HP_mf M M1 HPM MF1)|].
        split; [apply (clk_keep w3 R R1 M1 HK1); intros q Hq; apply FR1; eapply reg_in_sub; [| exact Hq]; reflexivity|].
        split; [exact TC1|].
        split; [rewrite R1_13; f_equal; unfold i; lia|]. split; [rewrite R1_12; f_equal; lia|].
        split; [clA_keepr; exact G11|].
        split; [exact Hl|]. split; [exact Hh0|]. split; [lia|]. split; [exact Hnn|]. lia. }
      destruct (IH (Datatypes.S j) bx I0 R1 M1 w3 len HL1) as (R2 & M2 & MS2 & MF2 & HM2 & HP2 & HK2 & TC2).
      exists R2, M2.
      split; [exact (mstepsF_trans s6a_segs RNG _ _ _ MS MS2)|].
      split; [eapply (ib_mframe_trans v); [exact MF1 | exact MF2]|].
      replace (Datatypes.S j + Datatypes.S c')%nat with (j + Datatypes.S (Datatypes.S c'))%nat in HM2, TC2 by lia.
      split; [exact HM2|]. split; [exact HP2|]. split; [exact HK2 | exact TC2].
  Qed.
End ClFill.
End FXG.
