(* ZIB_A, arm group Stored (g-residue,           ): the STORED copy loop over the walk's relation on the dsl ASan image
   (the twin of                           ): from the loop head +0x77c, PULL (IbA_Sto7a), ROOM (IbA_Sto8a) and the copy
   (IbA_Sto9a) each trip, by induction on the length, to inf_leave on BOut, or at length 0 to the end +0xa58: put back
   to frame 288 (IbMem6a.ibmem_put, from the state with frame 288's put), mode = TYPE, hold = bits = 0, the dispatch. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbFp6a IbMcF6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState InflateArms InfBack.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require DAImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require StackA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Segs6a ShadowE1.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require ShadowSym Callee6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.J6S Require Import InflMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require ZArmsGen.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbCtx6a IbLib6a IbRt6a IbMem6a IbIn6a IbWin6a IbA_Sto2a IbA_Sto3a IbA_Sto5a IbA_Sto6a IbA_Sto7a IbA_Sto8a IbA_Sto9a.
Import ListNotations.
Local Open Scope Z_scope.
#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Local Ltac keepr :=
  repeat match goal with
  | H : forall q, @?P q -> getr ?R' q = getr ?R q |- context [getr ?R' ?r] => rewrite (H r) by reflexivity
  | H : forall q, getr ?R' q = getr ?R q |- context [getr ?R' ?r] => rewrite (H r)
  end.
Local Ltac pickr k :=
  lazymatch k with
  | 0 => left | 1 => right; left | 2 => right; right; left | 3 => do 3 right; left | 4 => do 4 right; left
  | 5 => do 5 right; left | 6 => do 6 right; left | 7 => do 7 right
  end.
Local Ltac mfr k :=
  apply ib_mframe_w; rewrite ?length_Z_to_le_bytes; [lia | lia | intros ? ?; pickr k; lia].

(* frame 288's put written back over the state with an older one *)
Lemma bput_bput_id : forall (b : ibst) (p0 : Z), bput (bput b p0) (ir_put (w_r (b_w b))) = b.
Proof. intros [[s c [nx hv pt lf hd bt i o rt]] bi bo] p0. reflexivity. Qed.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

(* zlib 1.4 (                       ): IBMEM says nothing of put (bm_put is `exists p0`), so the state's put may be
   changed under it *)
Lemma ibmem_unput : forall (v : ibcv) (b : ibst) (p0 I0 : Z) (M : word -> option byte),
  IBMEM v (bput b p0) I0 M -> IBMEM v b I0 M.
Proof.
  intros v [[s c [nx hv pt lf hd bt i o rt]] bi bo] p0 I0 M HM.
  destruct HM; constructor; assumption.
Qed.

Section Mode.
  Variable v : ibcv.
  Hypothesis C : ibctx v.
  Local Abbreviation S := (bc_S v).

  (** a store of a mode other than LEN into state+8: IBMEM for the model state with that mode *)
  Lemma ibmem_modest : forall (b : ibst) (I0 : Z) (M : word -> option byte) (md : Z),
    IBMEM v b I0 M -> md <> LEN ->
    IBMEM v (bset_w b (wset_s (b_w b) (iset_mode (w_s (b_w b)) md))) I0 (wbytes M (zw (S + 8)) (Z_to_le_bytes 4 md)).
  Proof.
    intros b I0 M md HM Hmd.
    pose proof (bx_S v C) as (CS1 & CS2 & CS3). pose proof (bx_ZP v C) as (CZ1 & CZ2 & CZ3).
    pose proof (bx_W v C) as (CW1 & CW2 & CW3). pose proof (bx_d_SW v C) as DSW. pose proof (bx_d_ZS v C) as DZS.
    set (M' := wbytes M (zw (S + 8)) (Z_to_le_bytes 4 md)).
    apply (ibmem_sstore v b _ I0 M M' C HM (fun x Hx => wbytes_grows _ _ _ x Hx)).
    - intros x Hx _. subst M'. apply wbytes_inside; rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ];
        lia.
    - cbn [w_s wset_s]. pose proof (ibmem_sf v b I0 M HM) as (Smode & Slast & Sws & Swh & Swp & Swin & Stabs & Sarrs).
      unfold ib_sfields. cbn [iset_mode is_mode is_last is_wsize is_whave is_window].
      split; [subst M'; apply cell_write_same; lia|].
      split; [subst M'; apply cell_write_other; [exact Slast | ..]; rewrite ?length_Z_to_le_bytes; cbn; lia|].
      split; [subst M'; apply cell_write_other; [exact Sws | ..]; rewrite ?length_Z_to_le_bytes; cbn; lia|].
      split; [subst M'; apply cell_write_other; [exact Swh | ..]; rewrite ?length_Z_to_le_bytes; cbn; lia|].
      split; [subst M'; apply cell_write_other; [exact Swp | ..]; rewrite ?length_Z_to_le_bytes; cbn; lia|].
      split; [subst M'; apply cells_write_other; [exact Swin | ..]; rewrite ?length_Z_to_le_bytes; cbn; lia|].
      split; [intros Hd; exfalso; exact (Hmd Hd)|].
      apply (ibarrs_same v (w_s (b_w b))); [reflexivity .. |].
      subst M'. apply ibarrs_wbytes; [lia | lia | lia | rewrite length_Z_to_le_bytes; cbn; lia
                                     | rewrite length_Z_to_le_bytes; cbn; lia | rewrite length_Z_to_le_bytes; cbn; lia
                                     | exact Sarrs].
    - destruct (bm_zs _ _ _ _ HM) as ((ma & Cm) & _). exists ma.
      subst M'. apply cell_write_other; [exact Cm | ..]; rewrite ?length_Z_to_le_bytes; cbn; lia.
    - reflexivity.
    - reflexivity.
    - reflexivity.
    - reflexivity.
  Qed.
End Mode.

Section Loop.
  Variable v : ibcv.
  Hypothesis C : ibctx v.
  Variable RNG : footprint.
  Hypothesis FP : IBFP v RNG.
  Hypothesis AMEMCPY : asan_memcpy_run6aM.
  Local Abbreviation sp := (bc_sp v).
  Local Abbreviation FA := (fa_of (bc_sp v)).
  Local Abbreviation S := (bc_S v).
  Local Abbreviation CP := (bc_CP v).
  Local Abbreviation W := (bc_W v).

  (** the end (+0x9e4 at zlib 1.4, IbA_Sto2a.sto_end): mode = TYPE, hold = bits = 0, s6 = strm, s10 = in(), left back to
      frame 392 at the head; put stays in a2 (1.3.1 wrote it back to frame 288) *)
  Lemma sto_end_step : forall (b : ibst) (p0 I0 : Z) (R : bvmap 5 word) (M : word -> option byte),
    IBMEM v (bput b p0) I0 M -> IBFIXL v R -> STOREGS v b R ->
    ir_hold (w_r (b_w b)) = 0 -> ir_bits (w_r (b_w b)) = 0 ->
    0 <= ir_put (w_r (b_w b)) <= bc_WN v -> 0 <= ir_left (w_r (b_w b)) < 2 ^ 63 ->
    exists R' M', mstepsF s6a_segs RNG (mkst R (zw sto_Z) M s6a_rom) (mkst R' (zw pcb_disp) M' s6a_rom)
      /\ ib_arm_post v (BOk bool true (bset_w b (wset_s (b_w b) (iset_mode (w_s (b_w b)) TYPE)))) M R' M' pcb_disp.
  Proof.
    intros b p0 I0 R M HM HF HR Hhd Hbt Hp Hlf.
    pose proof HR as (G12 & G21 & G19 & G24 & G18 & G22 & G20).
    pose proof (bx_ZP v C) as (CZ1 & CZ2 & CZ3).
    pose proof (bx_sp v C) as (Csp1 & Csp2 & Csp3 & Csp4). pose proof (bx_S v C) as (CS1 & CS2 & CS3).
    pose proof (bx_CP v C) as (CC1 & CC2 & CC3). pose proof (bx_W v C) as (CW1 & CW2 & CW3).
    pose proof (bx_am v C) as (Am_C & Am_F & Am_N & Am_Z & Am_S & _).
    pose proof (fa_of_bounds (bc_sp v)) as (Fa1 & Fa2). unfold IB_SAVE in *.
    assert (S47 : S + 7176 <= 2 ^ 47) by (clear - Am_S; unfold amem_rng, SHB, HIGHMEM_LO in Am_S; lia).
    assert (W47 : W + bc_WN v <= 2 ^ 47).
    { pose proof (bx_am v C) as (_ & _ & _ & _ & _ & _ & Am_W & _). clear - Am_W CW1.
      unfold amem_rng, SHB, HIGHMEM_LO in Am_W; lia. }
    assert (DS : S + 7176 <= FA \/ FA + 472 <= S).
    { assert (P : forall x, S <= x < S + 7176 -> ~ (FA <= x < FA + (sp - FA))).
      { intros x Hx. pose proof (proj1 (proj2 (bx_d_sS v C x Hx))) as H. lia. }
      pose proof (ptw_iv S 7176 FA (sp - FA) ltac:(lia) ltac:(lia) P). lia. }
    assert (AmF : amem_rng FA 472) by (clear - Am_F Fa1 Fa2; unfold amem_rng in *; lia).
    pose proof HF as (F2 & F8 & F9 & F23 & F24 & F3 & F4).
    pose proof (bm_fr _ _ _ _ HM) as Hfr.
    pose proof (bm_sh _ _ _ _ HM) as (_ & _ & ZS & _).
    assert (Z47 : bc_ZP v + 112 <= 2 ^ 47) by (clear - Am_Z; unfold amem_rng, SHB, HIGHMEM_LO in Am_Z; lia).
    destruct (sto_end RNG M R FA S (bc_ZP v) (ir_left (w_r (b_w b))) F9 G19 ltac:(lia) ltac:(lia) CS3 ltac:(lia)
                ltac:(lia) DS Am_S AmF
                ltac:(apply (ib_fslot v M); [exact Hfr | unfold ib_fslots; cbn [In]; repeat (first [left; reflexivity | right])])
                ltac:(apply (shz0_cell s6a_segs M S 7176); [lia | lia | lia | exact ZS | lia])
                ltac:(apply (ib_fslot v M); [exact Hfr | unfold ib_fslots; cbn [In]; repeat (first [left; reflexivity | right])])
                ltac:(apply (ib_fslot v M); [exact Hfr | unfold ib_fslots; cbn [In]; repeat (first [left; reflexivity | right])])
                ltac:(apply (ib_fslot v M); [exact Hfr | unfold ib_fslots; cbn [In]; repeat (first [left; reflexivity | right])])
                ltac:(apply (ib_fslot v M); [exact Hfr | unfold ib_fslots; cbn [In]; repeat (first [left; reflexivity | right])])
                ltac:(intros x Hx; apply (bm_map_f _ _ _ _ HM); lia)
                ltac:(intros x Hx; apply (bm_map_S _ _ _ _ HM); lia)
                (fp_frame472 v RNG FP C) (fp_S v RNG FP) (fp_shS v RNG FP C))
      as (R1 & MS & R1_27 & R1_18 & R1_22 & R1_26 & FR1).
    pose proof (ibmem_modest v C b I0 _ TYPE (ibmem_unput v b p0 I0 M HM) ltac:(unfold TYPE, LEN; lia)) as HMm.
    exists R1. eexists. split; [exact MS|].
    unfold ib_arm_post. cbn [b_w bset_w].
    split; [apply (ib_mframe_trans v _ (wbytes M (zw (S + 8)) (Z_to_le_bytes 4 TYPE)) _); [mfr 3 | mfr 0]|].
    split; [reflexivity|].
    split; [exists I0; exact (ibmem_f400 v _ _ _ _ C HMm)|].
    split.
    { unfold IBHEAD. cbn [w_r wset_s]. split.
      { unfold IBFIX. split; [keepr; exact F2|]. split; [keepr; exact F8|]. split; [keepr; exact F9|].
        split; [keepr; exact F23|]. split; [keepr; exact F24|]. split; [keepr; exact F3|].
        split; [keepr; exact F4 | exact R1_22]. }
      split; [exact R1_26 | keepr; exact G19]. }
    split.
    { unfold IBVARS. cbv zeta. cbn [w_r wset_s]. rewrite Hhd, Hbt.
      split; [exact R1_27|]. split; [exact R1_18|]. split; [keepr; exact G21 | keepr; exact G12]. }
    cbn [w_r wset_s]. apply cell_write_same; lia.
  Qed.

  (** the loop, by induction on a bound of the length *)
  Lemma sto_loop : forall (n : nat) (F : Z) (b : ibst) (p0 I0 : Z) (R : bvmap 5 word) (M : word -> option byte),
    IBMEM v (bput b p0) I0 M -> IBFIXL v R -> STOREGS v b R ->
    cell s6a_segs M (S + 108) 4 (is_length (w_s (b_w b))) -> SI v b ->
    is_length (w_s (b_w b)) <= Z.of_nat n -> Z.of_nat n < F ->
    exists R' M' pc', mstepsF s6a_segs RNG (mkst R (zw sto_C) M s6a_rom) (mkst R' (zw pc') M' s6a_rom)
      /\ ib_arm_post v (sto_fin (bwhile F sto_cond sto_body b)) M R' M' pc'.
  Proof.
    induction n as [|n IH]; intros F b p0 I0 R M HM HF HR Clen HS Hn HFn.
    { exfalso. destruct HS as (S1 & _). lia. }
    pose proof HS as HS'.
    destruct HS' as (S1 & S2 & S3 & S4 & S5 & S6 & S7 & S8 & S9 & S10 & S11 & S12 & S13 & S14 & S15 & S16 & S17 & S18).
    rewrite (bwhile_trip F b ltac:(lia) ltac:(lia)), sto_body_eq.
    destruct (sto_pull_step v C RNG FP b p0 I0 R M HM HF HR Clen S15 ltac:(lia) ltac:(lia))
      as (R1 & M1 & pc1 & MS1 & MF1 & P1).
    destruct (PULL ZArmsGen.ib_in b) as [[] b1 | b1] eqn:EP; cbv beta iota.
    2:{ destruct P1 as (-> & HM1 & HF1 & HV1 & C400 & R1_22 & R1_19).
        exists R1, M1, pcb_leave. split; [exact MS1|].
        unfold ib_arm_post, sto_fin. split; [exact MF1|]. split; [reflexivity|].
        exact (conj HM1 (conj HF1 (conj HV1 (conj C400 (conj R1_22 R1_19))))). }
    destruct P1 as (-> & (I1 & HM1) & HF1 & HR1 & Clen1 & Hh1 & _).
    pose proof (si_pull v b b1 HS EP) as HS1. destruct (pull_keeps b b1 EP) as (Ks1 & Kp1 & Kl1).
    pose proof HS1 as HS1'.
    destruct HS1' as (T1 & T2 & T3 & T4 & T5 & T6 & T7 & T8 & T9 & T10 & T11 & T12 & T13 & T14 & T15 & T16 & T17 & T18).
    destruct (sto_room_step v C RNG FP b1 p0 I1 R1 M1 HM1 HF1 HR1 Clen1 T1 ltac:(lia) T7 T6 T8 T9 T10 T12 T16
                ltac:(unfold DslZlib.IB_OUT_MAX in *; lia) T18)
      as (R2 & M2 & pc2 & MS2 & MF2 & P2).
    destruct (ROOM ZArmsGen.ib_out b1) as [[] b2 | b2] eqn:ER; cbv beta iota.
    2:{ destruct P2 as (-> & HM2 & HF2 & HV2 & C400 & R2_22 & R2_19).
        exists R2, M2, pcb_leave. split; [exact (mstepsF_trans s6a_segs RNG _ _ _ MS1 MS2)|].
        unfold ib_arm_post, sto_fin. split; [exact (ib_mframe_trans v _ _ _ MF1 MF2)|]. split; [reflexivity|].
        exact (conj HM2 (conj HF2 (conj HV2 (conj C400 (conj R2_22 R2_19))))). }
    destruct P2 as (-> & (I2 & HM2) & HF2 & HR2 & Clen2 & Hl2).
    pose proof (si_room v b1 b2 HS1 ER) as HS2. destruct (room_keeps b1 b2 ER) as (Kl2 & Kh2).
    pose proof HS2 as HS2'.
    destruct HS2' as (U1 & U2 & U3 & U4 & U5 & U6 & U7 & U8 & U9 & U10 & U11 & U12 & U13 & U14 & U15 & U16 & U17 & U18).
    destruct (sto_copy_step v C RNG FP AMEMCPY b2 p0 I2 R2 M2 HM2 HF2 HR2 Clen2 U1 ltac:(rewrite Kh2; lia) Hl2 U6
                ltac:(lia) ltac:(lia) U13)
      as (R3 & M3 & pc3 & MS3 & MF3 & HM3 & HF3 & HR3 & Clen3 & [(Hne & ->) | (Hz & ->)]).
    - pose proof (si_copy v b2 HS2 ltac:(rewrite Kh2; lia) Hl2 Hne) as HS3.
      assert (Hlt : is_length (w_s (stored_copy (b_w b2))) < is_length (w_s (b_w b2))).
      { unfold stored_copy. cbn [w_s iset_length is_length]. rewrite wrap32_id by lia. lia. }
      destruct (IH (F - 1) (bset_w b2 (stored_copy (b_w b2))) p0 I2 R3 M3 HM3 HF3 HR3 Clen3 HS3
                  ltac:(cbn [b_w bset_w]; rewrite Kl2, Ks1 in *; lia) ltac:(lia))
        as (R' & M' & pc' & MS' & POST).
      exists R', M', pc'.
      split; [exact (mstepsF_trans s6a_segs RNG _ _ _ MS1 (mstepsF_trans s6a_segs RNG _ _ _ MS2
                       (mstepsF_trans s6a_segs RNG _ _ _ MS3 MS')))|].
      unfold ib_arm_post in POST |- *. destruct POST as (MF' & POST). split; [|exact POST].
      exact (ib_mframe_trans v _ _ _ MF1 (ib_mframe_trans v _ _ _ MF2 (ib_mframe_trans v _ _ _ MF3 MF'))).
    - rewrite (bwhile_done (F - 1) (bset_w b2 (stored_copy (b_w b2))) Hz).
      destruct (sto_end_step (bset_w b2 (stored_copy (b_w b2))) p0 I2 R3 M3 HM3 HF3 HR3
                  ltac:(cbn [b_w bset_w stored_copy w_r irset_left irset_put irset_have irset_next ir_hold]; exact U3)
                  ltac:(cbn [b_w bset_w stored_copy w_r irset_left irset_put irset_have irset_next ir_bits]; exact U4)
                  ltac:(cbn [b_w bset_w stored_copy w_r irset_left irset_put irset_have irset_next ir_put];
                        cbv zeta; lia)
                  ltac:(cbn [b_w bset_w stored_copy w_r irset_left irset_put irset_have irset_next ir_left];
                        cbv zeta; rewrite ?wrap32_id by lia; lia))
        as (R4 & M4 & MS4 & POST).
      exists R4, M4, pcb_disp.
      split; [exact (mstepsF_trans s6a_segs RNG _ _ _ MS1 (mstepsF_trans s6a_segs RNG _ _ _ MS2
                       (mstepsF_trans s6a_segs RNG _ _ _ MS3 MS4)))|].
      unfold ib_arm_post in POST |- *. destruct POST as (MF4 & POST). split; [|exact POST].
      exact (ib_mframe_trans v _ _ _ MF1 (ib_mframe_trans v _ _ _ MF2 (ib_mframe_trans v _ _ _ MF3 MF4))).
  Qed.
End Loop.
End FXG.
