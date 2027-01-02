(* ZIB_A, arm group TABLE (       ,           ): the ASan twin of                 CODELENS's repeat end over the
   relation, shared by 16 / 17 / 18, on IbA_Cl6c / Cl6d's walks. From the repeat's check (cl_K, len in a1, copy in a2,
   s3 = S + 148; s9 may still be NEEDBITS' bit counter, and the check reloads in_desc from frame 392): too many lengths
   is "invalid bit length repeat" to the dispatch (cl_tail_rel's false case), else the fill (IbA_Cl11a) to the loop's
   check, against cl_end. ibmem_bad: IBMEM across go_bad's two stores (the message, mode = BAD). *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbCtx6a IbLib6a IbMem6a IbPull6a IbIn6a IbA_Tab0a IbA_Tab1a IbA_Tab3a IbA_Tab6a IbA_Tab8a IbA_Tab9a IbA_Tab11a IbA_Tab12a IbA_Tab13a IbA_Tab16a IbA_Cl1a IbA_Cl1b IbA_Cl2a IbA_Cl6a IbA_Cl6c IbA_Cl6d IbA_ClMa IbA_Cl9a IbA_Cl10a IbA_Cl11a.
Import ListNotations.
Local Open Scope Z_scope.
#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

Section ClTail.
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
  Local Abbreviation ZP := (bc_ZP v).

  (** IBMEM across go_bad's stores (any message address at ZP + 48, mode = BAD at S + 8) *)
  Lemma ibmem_bad : forall (bx : ibst) (I0 : Z) (M : word -> option byte) (w' : iw) (msga : Z),
    IBMEM v bx I0 M -> 0 <= msga < 2 ^ 64 -> w_s w' = iset_mode (w_s (b_w bx)) BAD ->
    ir_put (w_r w') = ir_put (w_r (b_w bx)) -> ir_next (w_r w') = ir_next (w_r (b_w bx)) ->
    ir_have (w_r w') = ir_have (w_r (b_w bx)) -> ic_input (w_c w') = ic_input (w_c (b_w bx)) ->
    let M7 := wbytes (wbytes M (zw (ZP + 48)) (Z_to_le_bytes 8 msga)) (zw (S + 8)) (Z_to_le_bytes 4 BAD) in
    IBMEM v (bset_w bx w') I0 M7 /\ ib_mframe v M M7.
  Proof.
    intros bx I0 M w' msga HM Hm Es Ep En Eh Ei M7.
    pose proof (bx_S v C) as (CS1 & CS2 & CS3). pose proof (bx_ZP v C) as (CZ1 & CZ2 & CZ3).
    pose proof (bx_W v C) as (CW1 & CW2 & CW3).
    pose proof (bx_am v C) as (Am_C & Am_F & Am_N & Am_Z & Am_S & _).
    pose proof (bx_d_SW v C) as DSW. pose proof (bx_d_ZS v C) as DZS. pose proof (bx_d_ZW v C) as DZW.
    assert (S47 : S + 7176 <= 2 ^ 47) by (clear - Am_S; unfold amem_rng, SHB, HIGHMEM_LO in Am_S; lia).
    assert (Z47 : ZP + 112 <= 2 ^ 47) by (clear - Am_Z; unfold amem_rng, SHB, HIGHMEM_LO in Am_Z; lia).
    split.
    - pose proof (ibmem_sf v _ _ _ HM) as SF.
      destruct SF as (Smode & Slast & Sws & Swh & Swp & Swin & Stabs & Sarrs).
      apply (ibmem_sstore v bx _ I0 M M7 C HM); [intros x Hx; subst M7; apply wbytes_grows, wbytes_grows, Hx
                                                 | | | | exact Ep | exact En | exact Eh | exact Ei].
      + intros x X1 X2. subst M7. rewrite !wbytes_inside; rewrite ?length_Z_to_le_bytes; first [reflexivity | tb_zl].
      + rewrite Es. unfold ib_sfields.
        cbn [is_mode is_last is_wsize is_whave is_window is_lencode is_distcode is_lenbits is_distbits is_codes iset_mode].
        subst M7.
        split; [apply cell_write_same; lia|].
        split; [apply cell_write_other; [apply cell_write_other; [exact Slast | ..] | ..]; tb_len|].
        split; [apply cell_write_other; [apply cell_write_other; [exact Sws | ..] | ..]; tb_len|].
        split; [apply cell_write_other; [apply cell_write_other; [exact Swh | ..] | ..]; tb_len|].
        split; [apply cell_write_other; [apply cell_write_other; [exact Swp | ..] | ..]; tb_len|].
        split; [apply cells_write_other; [apply cells_write_other; [exact Swin | ..] | ..]; tb_len|].
        split; [intros Hmo; exfalso; vm_compute in Hmo; discriminate Hmo|].
        apply (ibarrs_wbytes v); [lia | lia | lia | tb_len | tb_len | tb_len |].
        apply (ibarrs_wbytes v); [lia | lia | lia | tb_len | tb_len | tb_len | exact Sarrs].
      + exists msga. subst M7. apply cell_write_other; [apply cell_write_same; lia | ..]; tb_len.
    - subst M7. apply (ib_mframe_trans v _ (wbytes M (zw (ZP + 48)) (Z_to_le_bytes 8 msga)) _); [clA_mfr 4 | clA_mfr 3].
  Qed.

  (** the repeat's check onwards, against cl_end (Some (len, copy)). zlib 1.4 (                       ): at cl_K s6 may
      still be the PULL's bits copy (IBFIXL), s10 = ZP, s4 = nlen's shadow address; the check restores s6 = s10; the BAD
      end also states left's cell 392 (the dispatch head's store) *)
  Lemma cl_tail_rel : forall (bx : ibst) (I0 : Z) (R : bvmap 5 word) (M : word -> option byte) (len copy : Z),
    let w3 := b_w bx in let s3 := w_s w3 in
    IBMEM v bx I0 M -> HP M -> IBFIXL v R -> IBVARS3 w3 R -> tkeep v w3 R M -> tfr2 v M -> tcells v s3 M ->
    getr R 20 = zw ((S + 148) / 2 ^ 3 + 2147450880) -> getr R 26 = zw ZP -> getr R 24 = zw (S + 1384) ->
    getr R 11 = zw len -> getr R 12 = zw copy ->
    cell s6a_segs M (S + 120) 8 (S + 1384) -> cell s6a_segs M (S + 136) 4 (is_lenbits s3) ->
    cell s6a_segs M (S + 160) 8 (S + 1384 + 4 * is_next s3) ->
    0 <= len < 65536 -> 3 <= copy <= 138 ->
    257 <= is_nlen s3 <= 286 -> 1 <= is_ndist s3 <= 30 -> 0 <= is_have s3 < is_nlen s3 + is_ndist s3 ->
    match cl_end (Some (len, copy)) w3 with
    | ARun true w' => exists R1 M1, mstepsF s6a_segs RNG (mkst R (zw cl_K) M s6a_rom) (mkst R1 (zw cl_J) M1 s6a_rom)
        /\ ib_mframe v M M1 /\ IBMEM v (bset_w bx w') I0 M1 /\ HP M1 /\ clk v w' R1 M1 /\ tcells v (w_s w') M1
        /\ w_r w' = w_r w3 /\ w_c w' = w_c w3 /\ is_mode (w_s w') = is_mode s3
        /\ is_lenbits (w_s w') = is_lenbits s3 /\ is_next (w_s w') = is_next s3
        /\ is_nlen (w_s w') = is_nlen s3 /\ is_ndist (w_s w') = is_ndist s3
        /\ is_have (w_s w') = is_have s3 + copy
    | ARun false w' => exists R1 M1, mstepsF s6a_segs RNG (mkst R (zw cl_K) M s6a_rom) (mkst R1 (zw pcb_disp) M1 s6a_rom)
        /\ ib_mframe v M M1 /\ IBMEM v (bset_w bx w') I0 M1 /\ HP M1 /\ IBHEAD v w' R1 /\ IBVARS v w' R1
        /\ cell s6a_segs M1 (FA + 392) 8 (ir_left (w_r w'))
    | _ => False
    end.
  Proof.
    fp_ctx v C RNG FP.
    intros bx I0 R M len copy w3 s3 HM HPM HF HV TK T2 TC G20 G26 G24 G11 G12 C104 C120 C144 Hl Hc Hnl Hnd Hh.
    clA_ctx v C HM.
    assert (C384 : cell s6a_segs M (FA + 384) 8 (S + 156)) by tb_fs.
    assert (C88 : cell s6a_segs M (FA + 88) 8 ((S + 152) / 2 ^ 3 + 2147450880))
      by (destruct TK as (_ & _ & (_ & T88 & _) & _); exact T88).
    assert (C232 : cell s6a_segs M (FA + 232) 8 (S + 148)) by tb_fs.
    assert (C216 : cell s6a_segs M (FA + 224) 8 (S + 152)) by tb_fs.
    assert (C401 : cell s6a_segs M (FA + 400) 8 AddrA.f_ib_in) by tb_fs.
    assert (W392 : forall x : word, FA + 392 <= bv_unsigned x < FA + 400 -> M x <> None)
      by (intros y Hy; apply (bm_map_f _ _ _ _ HM); lia).
    assert (C440 : cell s6a_segs M (FA + 440) 8 (S + 168)) by tb_fs.
    assert (C184 : cell s6a_segs M (FA + 192) 8 (shadow_of (ZP + 48))) by tb_fs.
    assert (C192 : cell s6a_segs M (FA + 200) 8 (ZP + 48)) by tb_fs.
    assert (C368 : cell s6a_segs M (FA + 360) 8 (shadow_of (S + 8))) by tb_fs.
    assert (C376 : cell s6a_segs M (FA + 368) 8 (S + 8)) by tb_fs.
    assert (Cbad : cell s6a_segs M (FA + 272) 8 BAD) by tb_fs.
    assert (ShZ : cell s6a_segs M (shadow_of (ZP + 48)) 1 0)
      by (apply (shz0_cell s6a_segs M ZP 112); [lia | lia | lia | exact ZZ | lia]).
    assert (Sh8 : cell s6a_segs M (shadow_of (S + 8)) 1 0)
      by (apply (shz0_cell s6a_segs M S 7176); [lia | lia | lia | exact ZS | lia]).
    assert (WS : forall x : word, S + 156 <= bv_unsigned x < S + 160 -> M x <> None)
      by (intros y Hy; apply (bm_map_S _ _ _ _ HM); lia).
    assert (WL : forall x : word, S + 168 <= bv_unsigned x < S + 808 -> M x <> None)
      by (intros y Hy; apply (bm_map_S _ _ _ _ HM); lia).
    assert (WZ : forall x : word, ZP + 48 <= bv_unsigned x < ZP + 56 -> M x <> None)
      by (intros y Hy; apply (bm_map_Z _ _ _ _ HM); lia).
    assert (W8 : forall x : word, S + 8 <= bv_unsigned x < S + 12 -> M x <> None)
      by (intros y Hy; apply (bm_map_S _ _ _ _ HM); lia).
    pose proof HF as (F2 & F8 & F9 & F23 & F24 & F3 & F4). pose proof HV as (V26 & V18 & V21).
    pose proof TK as (T22 & CL & TF & Hlf & CPt & Hb & Hhd & Hin).
    pose proof TC as (A128 & A132 & A136 & A140).
    assert (HFA : 0 < FA < 2 ^ 59) by lia. assert (HS : 0 < S < 2 ^ 47) by lia.
    assert (HZ : 0 < ZP < 2 ^ 47) by lia.
    assert (HFN : 472 <= bc_sp v - FA) by lia.
    assert (DZF' : ZP + 112 <= FA \/ FA + (bc_sp v - FA) <= ZP) by exact DZF.
    destruct (Z_lt_le_dec (is_nlen s3 + is_ndist s3) (is_have s3 + copy)) as [Hbad|Hok].
    - rewrite (end_bad len copy w3 Hbad).
      pose proof (cl_k_bad M R FA S ZP (bc_sp v - FA) (ir_left (w_r w3)) (bc_W v + ir_put (w_r w3))) as W. clA_feed W.
      specialize (W (is_have s3) (is_nlen s3) (is_ndist s3) copy). clA_feed W.
      destruct W as (R1 & MS & R1_19 & R1_12 & R1_26 & R1_22 & FR1).
      destruct (ibmem_bad bx I0 M (badw w3) tab_msg_rep HM ltac:(unfold tab_msg_rep; lia)
                  eq_refl eq_refl eq_refl eq_refl eq_refl) as (HM1 & MF1).
      exists R1. eexists. split; [exact MS|].
      split; [apply (ib_mframe_trans v _ _ _ MF1); clA_mfr 0|].
      split; [exact (ibmem_f400 v _ _ _ _ C HM1)|].
      split; [refine (HP_mf M _ HPM _); apply (ib_mframe_trans v _ _ _ MF1); clA_mfr 0|].
      split.
      { unfold IBHEAD. split.
        { unfold IBFIX. rewrite R1_22. clA_keepr. repeat split; assumption. }
        split; [exact R1_26 | exact R1_19]. }
      split.
      { unfold IBVARS. cbv zeta. cbn [badw w_r wset_s wset_c]. clA_keepr.
        split; [exact V26|]. split; [exact V18|]. split; [exact V21 | exact R1_12]. }
      cbn [badw w_r wset_s wset_c]. apply cell_write_same; lia.
    - rewrite (end_ok len copy w3 Hok).
      change (w_s w3) with s3. rewrite (rep_fillf_eq copy len s3 ltac:(lia) ltac:(lia) ltac:(lia)).
      pose proof (cl_k_ok M R FA S) as W. clA_feed W.
      specialize (W ZP (is_have s3) (is_nlen s3) (is_ndist s3) copy). clA_feed W.
      destruct W as (R1 & MS1 & R1_13 & R1_22 & FR1).
      assert (HL : flr v HP bx I0 R1 M w3 len 0 (Z.to_nat copy)).
      { unfold flr. fold s3. cbn [fillL].
        split.
        { apply (ibmem_ws v C bx _ I0 M HM); [| reflexivity | reflexivity | reflexivity | reflexivity].
          pose proof (ibmem_sf v _ _ _ HM) as SF. exact SF. }
        split; [exact HPM|].
        split.
        { unfold clk. split; [unfold IBFIX; rewrite R1_22; clA_keepr; repeat split; assumption|].
          split; [unfold IBVARS3; clA_keepr; exact HV|].
          split; [unfold tkeep; cbv zeta; clA_keepr; exact TK|]. split; [exact T2|].
          split; [clA_keepr; exact G20|]. split; [clA_keepr; exact G26|]. split; [clA_keepr; exact G24|]. auto. }
        split; [exact TC|].
        split; [rewrite R1_13; f_equal; lia|]. split; [clA_keepr; rewrite G12; f_equal; lia|].
        split; [clA_keepr; exact G11|].
        split; [exact Hl|]. split; [lia|]. split; [lia|]. split; [lia|]. lia. }
      destruct (cl_fill_rel v C RNG FP HP HP_mf (Z.to_nat copy) 0 bx I0 R1 M w3 len HL)
        as (R2 & M2 & MS2 & MF2 & HM2 & HP2 & HK2 & TC2).
      cbv zeta in *. fold s3 in HM2, TC2.
      replace (Z.of_nat (0 + Z.to_nat copy)) with copy in HM2, TC2 by lia.
      replace (0 + Z.to_nat copy)%nat with (Z.to_nat copy) in HM2, TC2 by lia.
      exists R2, M2. split; [exact (mstepsF_trans s6a_segs RNG _ _ _ MS1 MS2)|].
      split; [exact MF2|]. split; [exact HM2|]. split; [exact HP2|]. split; [exact HK2|]. split; [exact TC2|].
      cbn [w_s w_r w_c wset_s is_mode is_lenbits is_next is_nlen is_ndist is_have iset_have iset_lens].
      repeat split; reflexivity.
  Qed.
End ClTail.
End FXG.
