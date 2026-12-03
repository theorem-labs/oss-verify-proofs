(* ZIB_A, arm group Stored (g-residue,           ): STORED after its NEEDBITS(32) over the walk's relation on the dsl
   ASan image (the twin of                               ): the length check +0x738; passed, the length stored and on
   to the copy loop (IbA_Sto10a.sto_loop) or, at length 0, the end (sto_end_step); failed, "invalid stored block
   lengths" and mode = BAD, the head. Also the model's back_step at STORED by lift's answer (J6BP/IbA_Stored5p's).
   zlib 1.4 (unit-d           ): the check is + 0x714 and its walks are             's IbA_Sto2a (sto_chk_ok /
   sto_chk_ok0 / sto_chk_bad). At the check: IBFIXL (s6 holds W + put, from the arm's `mv s6,a2`), hold / bits / have
   in registers (IbA_Sto6a.IBVARS3S), s4 = (S + 108) >> 3 and s10 = in() from the arm (IbCtx6a.IBARM), left in frame
   392. Length 0 goes straight to the end + 0x9e4 with s2 / s6 / s8 as NEEDBITS and the arm left them, so the end is
   sto_end_step0 here (IbA_Sto10a.sto_end_step's walk with only the registers the end reads). *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Segs6a ShadowE1.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require ShadowSym Callee6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.J6S Require Import InflMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require ZArmsGen.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbCtx6a IbLib6a IbRt6a IbMem6a IbIn6a IbPull6a IbWin6a IbA_Type4a IbA_Sto1a IbA_Sto2a IbA_Sto5a IbA_Sto6a IbA_Sto7a IbA_Sto10a.
Import ListNotations.
Local Open Scope Z_scope.
#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
(* A08 speed kit step 6 (            ): lia over Z arithmetic only, the full lia as fallback. is_arithD / keep_arithD =
              's is_arithZ / keep_arith (                     ) plus the \/ case. *)
Local Ltac is_arithD T :=
  lazymatch T with
  | ?A /\ ?B => is_arithD A; is_arithD B
  | ?A \/ ?B => is_arithD A; is_arithD B
  | @eq Z _ _ => idtac
  | ~ (@eq Z _ _) => idtac
  | Z.le _ _ => idtac
  | Z.lt _ _ => idtac
  | Z.ge _ _ => idtac
  | Z.gt _ _ => idtac
  end.
Local Ltac keep_arithD :=
  repeat match goal with
         | H : ?T |- _ =>
             lazymatch type of T with Prop => idtac end;
             tryif is_arithD T then fail else clear H
         end.
Local Ltac lia_k := first [ (keep_arithD; lia) | lia ].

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

(* A08 speed (        ): IbA_Type4a's tj_mf with each side goal's lia shown first only its arithmetic facts (Z
   (in)equalities, their conjunctions and negations) and no layout disjunction, the full lia after it: a text-local copy
   of IbA_Type4a's speed-edition t4_* block (Local there, so not visible here) *)
Local Ltac s11_atU T :=
  lazymatch T with
  | ?A /\ ?B => s11_atU A; s11_atU B
  | ?A \/ ?B => s11_atU A; s11_atU B
  | @eq Z _ _ => idtac
  | Z.le _ _ => idtac
  | Z.lt _ _ => idtac
  | Z.ge _ _ => idtac
  | Z.gt _ _ => idtac
  end.
Local Ltac s11_at T :=
  lazymatch T with
  | ?A /\ ?B => s11_at A; s11_at B
  | ~ ?A => s11_atU A
  | @eq Z _ _ => idtac
  | Z.le _ _ => idtac
  | Z.lt _ _ => idtac
  | Z.ge _ _ => idtac
  | Z.gt _ _ => idtac
  end.
Local Ltac s11_keep :=
  repeat match goal with
         | H : ?T |- _ =>
             lazymatch type of T with Prop => idtac end;
             tryif s11_at T then fail else clear H
         end.
Local Ltac s11_zl := cbn [Z.of_nat Pos.of_succ_nat Pos.succ]; first [ (s11_keep; lia) | lia ].
Local Ltac s11_mf :=
  split; [intros ? ?; repeat apply wbytes_grows; assumption|];
  intros ? ? ? ? ? ? ? ? ?; rewrite !wbytes_inside; rewrite ?length_Z_to_le_bytes; first [reflexivity | s11_zl].

(** the model's back_step at STORED, by lift's answer (J6BP/IbA_Stored5p, verbatim) *)
Lemma sto_back_ok : forall (b bx : @bst ZArmsGen.ib_inst ZArmsGen.ib_outst) (w1 : iw),
  is_mode (w_s (b_w b)) = STORED ->
  (Z.land (ir_hold (w_r w1)) 65535 = Z.lxor (Z.shiftr (ir_hold (w_r w1)) 16) 65535 ->
     lift ZArmsGen.ib_in back_stored_am b = BOk bool true (bset_w bx (sto_okw w1))) ->
  (Z.land (ir_hold (w_r w1)) 65535 <> Z.lxor (Z.shiftr (ir_hold (w_r w1)) 16) 65535 ->
     lift ZArmsGen.ib_in back_stored_am b = BOk bool false (bset_w bx (sto_badw w1))) ->
  back_step ZArmsGen.ib_in ZArmsGen.ib_out b =
  if Z.land (ir_hold (w_r w1)) 65535 =? Z.lxor (Z.shiftr (ir_hold (w_r w1)) 16) 65535
  then sto_fin (bwhile 65537 sto_cond sto_body (bset_w bx (sto_okw w1)))
  else BOk bool true (bset_w bx (sto_badw w1)).
Proof.
  intros b bx w1 Hm Hok Hbad. rewrite (back_step_stored b Hm), back_STORED_eq.
  destruct (Z.eqb_spec (Z.land (ir_hold (w_r w1)) 65535) (Z.lxor (Z.shiftr (ir_hold (w_r w1)) 16) 65535)) as [E|E].
  - rewrite (Hok E). unfold sto_fin. destruct (bwhile 65537 sto_cond sto_body (bset_w bx (sto_okw w1))); reflexivity.
  - rewrite (Hbad E). reflexivity.
Qed.
Lemma sto_back_out : forall (b b' : @bst ZArmsGen.ib_inst ZArmsGen.ib_outst),
  is_mode (w_s (b_w b)) = STORED -> lift ZArmsGen.ib_in back_stored_am b = BOut bool b' ->
  back_step ZArmsGen.ib_in ZArmsGen.ib_out b = BOut bool b'.
Proof. intros b b' Hm E. rewrite (back_step_stored b Hm), back_STORED_eq, E. reflexivity. Qed.

Lemma land16 : forall h, Z.land h 65535 = h mod 2 ^ 16.
Proof. intros h. change 65535 with (Z.ones 16). apply Z.land_ones. lia. Qed.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

Section Tail.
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
  Local Abbreviation ZP := (bc_ZP v).

  (* the arm's model facts beyond length / mode / hold / bits (SI's tail, as J6BP's SA) *)
  Definition SA (b : ibst) : Prop :=
    0 <= ir_have (w_r (b_w b)) < 2 ^ 31 /\ 0 <= ir_put (w_r (b_w b)) /\ 0 <= ir_left (w_r (b_w b))
    /\ ir_put (w_r (b_w b)) + ir_left (w_r (b_w b)) = is_wsize (w_s (b_w b))
    /\ 0 < is_wsize (w_s (b_w b)) <= 32768 /\ is_wsize (w_s (b_w b)) <= bc_WN v
    /\ is_wsize (w_s (b_w b)) <= arr_len (is_window (w_s (b_w b)))
    /\ (forall j, 0 <= j < is_wsize (w_s (b_w b)) -> 0 <= arr_get (is_window (w_s (b_w b))) j < 256)
    /\ (forall j, 0 <= j < ir_have (w_r (b_w b)) ->
                  0 <= arr_get (ic_input (w_c (b_w b))) (ir_next (w_r (b_w b)) + j) < 256)
    /\ (forall j, 0 <= arr_get (arr_of_list (snd (b_i b))) j < 256) /\ zlength (snd (b_i b)) < 2 ^ 31
    /\ 0 <= ZArmsGen.ibo_total (b_o b) <= DslZlib.IB_OUT_MAX
    /\ 0 <= ZArmsGen.ibo_calls (b_o b) <= ZArmsGen.ibo_total (b_o b)
    /\ 0 <= ZArmsGen.ibo_h (b_o b) < 2 ^ 64.

  (* SA across BYTEBITS and the pulls of NEEDBITS(32) (the state's fields, put and left are kept) *)
  Lemma sa_keep : forall (b : ibst) (w' : iw), SA b ->
    w_s w' = w_s (b_w b) -> ir_put (w_r w') = ir_put (w_r (b_w b)) -> ir_left (w_r w') = ir_left (w_r (b_w b)) ->
    0 <= ir_have (w_r w') < 2 ^ 31 ->
    (forall j, 0 <= j < ir_have (w_r w') -> 0 <= arr_get (ic_input (w_c w')) (ir_next (w_r w') + j) < 256) ->
    SA (bset_w b w').
  Proof.
    intros b w' HA Es Ep El Hh Hin.
    destruct HA as (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9 & A10 & A11 & A12 & A13 & A14).
    unfold SA. cbn [b_w bset_w b_i b_o]. rewrite Es, Ep, El.
    split; [exact Hh|]. split; [exact A2|]. split; [exact A3|]. split; [exact A4|]. split; [exact A5|].
    split; [exact A6|]. split; [exact A7|]. split; [exact A8|]. split; [exact Hin|]. split; [exact A10|].
    split; [exact A11|]. split; [exact A12|]. split; [exact A13 | exact A14].
  Qed.

  (** the end straight from the check (zlib 1.4, length 0): IbA_Sto10a.sto_end_step's walk and post, from put (a2),
      have (s5) and left (s3) alone: the copy loop's other registers (STOREGS) are not set on this path *)
  Lemma sto_end_step0 : forall (b : ibst) (p0 I0 : Z) (R : bvmap 5 word) (M : word -> option byte),
    IBMEM v (bput b p0) I0 M -> IBFIXL v R ->
    getr R 12 = zw (W + ir_put (w_r (b_w b))) -> getr R 21 = zw (ir_have (w_r (b_w b))) ->
    getr R 19 = zw (ir_left (w_r (b_w b))) ->
    ir_hold (w_r (b_w b)) = 0 -> ir_bits (w_r (b_w b)) = 0 ->
    0 <= ir_put (w_r (b_w b)) <= bc_WN v -> 0 <= ir_left (w_r (b_w b)) < 2 ^ 63 ->
    exists R' M', mstepsF s6a_segs RNG (mkst R (zw sto_Z) M s6a_rom) (mkst R' (zw pcb_disp) M' s6a_rom)
      /\ ib_arm_post v (BOk bool true (bset_w b (wset_s (b_w b) (iset_mode (w_s (b_w b)) TYPE)))) M R' M' pcb_disp.
  Proof.
    intros b p0 I0 R M HM HF G12 G21 G19 Hhd Hbt Hp Hlf.
    pose proof (bx_ZP v C) as (CZ1 & CZ2 & CZ3).
    pose proof (bx_sp v C) as (Csp1 & Csp2 & Csp3 & Csp4). pose proof (bx_S v C) as (CS1 & CS2 & CS3).
    pose proof (bx_CP v C) as (CC1 & CC2 & CC3). pose proof (bx_W v C) as (CW1 & CW2 & CW3).
    pose proof (bx_am v C) as (Am_C & Am_F & Am_N & Am_Z & Am_S & _).
    pose proof (fa_of_bounds (bc_sp v)) as (Fa1 & Fa2). unfold IB_SAVE in *.
    assert (S47 : S + 7176 <= 2 ^ 47) by (clear - Am_S; unfold amem_rng, SHB, HIGHMEM_LO in Am_S; lia).
    assert (DS : S + 7176 <= FA \/ FA + 472 <= S).
    { assert (P : forall x, S <= x < S + 7176 -> ~ (FA <= x < FA + (sp - FA))).
      { intros x Hx. pose proof (proj1 (proj2 (bx_d_sS v C x Hx))) as H. lia. }
      pose proof (ptw_iv S 7176 FA (sp - FA) ltac:(lia) ltac:(lia) P). lia. }
    assert (AmF : amem_rng FA 472) by (clear - Am_F Fa1 Fa2; unfold amem_rng in *; lia).
    pose proof HF as (F2 & F8 & F9 & F23 & F25 & F3 & F4).
    pose proof (bm_fr _ _ _ _ HM) as Hfr.
    pose proof (bm_sh _ _ _ _ HM) as (_ & _ & ZS & _).
    assert (Z47 : ZP + 112 <= 2 ^ 47) by (clear - Am_Z; unfold amem_rng, SHB, HIGHMEM_LO in Am_Z; lia).
    destruct (sto_end RNG M R FA S ZP (ir_left (w_r (b_w b))) F9 G19 ltac:(lia) ltac:(lia) CS3 ltac:(lia)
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
        split; [keepr; exact F23|]. split; [keepr; exact F25|]. split; [keepr; exact F3|].
        split; [keepr; exact F4 | exact R1_22]. }
      split; [exact R1_26 | keepr; exact G19]. }
    split.
    { unfold IBVARS. cbv zeta. cbn [w_r wset_s]. rewrite Hhd, Hbt.
      split; [exact R1_27|]. split; [exact R1_18|]. split; [keepr; exact G21 | keepr; exact G12]. }
    cbn [w_r wset_s]. apply cell_write_same; lia.
  Qed.

  (** the length check at + 0x714 (zlib 1.4; 1.3.1: + 0x738): passed (the length store, then the copy loop or the
      end), or "invalid stored block lengths" (mode = BAD) *)
  Lemma sto_from_chk : forall (bx : ibst) (w2 : iw) (I : Z) (R : bvmap 5 word) (M : word -> option byte),
    IBMEM v (bset_w bx w2) I M -> IBFIXL v R -> IBVARS3S w2 R ->
    getr R 20 = zw (Z.shiftr (S + 108) 3) -> getr R 22 = zw (W + ir_put (w_r w2)) ->
    getr R 26 = zw AddrA.f_ib_in -> cell s6a_segs M (FA + 392) 8 (ir_left (w_r w2)) ->
    0 <= ir_hold (w_r w2) < 2 ^ 64 -> is_mode (w_s w2) = STORED -> SA (bset_w bx w2) ->
    exists R' M' pc', mstepsF s6a_segs RNG (mkst R (zw sto_E) M s6a_rom) (mkst R' (zw pc') M' s6a_rom)
      /\ ib_arm_post v (if Z.land (ir_hold (w_r w2)) 65535 =? Z.lxor (Z.shiftr (ir_hold (w_r w2)) 16) 65535
                        then sto_fin (bwhile 65537 sto_cond sto_body (bset_w bx (sto_okw w2)))
                        else BOk bool true (bset_w bx (sto_badw w2))) M R' M' pc'.
  Proof.
    intros bx w2 I R M HM HF HV G20 G22 G26 C392 Hh Hm HA.
    pose proof (fp_frame472 v RNG FP C) as Rf. pose proof (fp_S v RNG FP) as Rs. pose proof (fp_shS v RNG FP C) as Rsh.
    pose proof (bx_sp v C) as (Csp1 & Csp2 & Csp3 & Csp4). pose proof (bx_S v C) as (CS1 & CS2 & CS3).
    pose proof (bx_CP v C) as (CC1 & CC2 & CC3). pose proof (bx_ZP v C) as (CZ1 & CZ2 & CZ3).
    pose proof (bx_W v C) as (CW1 & CW2 & CW3).
    pose proof (bx_am v C) as (Am_C & Am_F & Am_N & Am_Z & Am_S & _ & Am_W & _).
    pose proof (fa_of_bounds (bc_sp v)) as (Fa1 & Fa2). unfold IB_SAVE in *.
    assert (S47 : S + 7176 <= 2 ^ 47) by (clear - Am_S; unfold amem_rng, SHB, HIGHMEM_LO in Am_S; lia).
    assert (Z47 : ZP + 112 <= 2 ^ 47) by (clear - Am_Z; unfold amem_rng, SHB, HIGHMEM_LO in Am_Z; lia).
    assert (W47 : W + bc_WN v <= 2 ^ 47) by (clear - Am_W CW1; unfold amem_rng, SHB, HIGHMEM_LO in Am_W; lia).
    assert (DS : S + 7176 <= FA \/ FA + 472 <= S).
    { assert (P : forall x, S <= x < S + 7176 -> ~ (FA <= x < FA + (sp - FA))).
      { intros x Hx. pose proof (proj1 (proj2 (bx_d_sS v C x Hx))) as H. lia. }
      pose proof (ptw_iv S 7176 FA (sp - FA) ltac:(lia) ltac:(lia) P). lia. }
    assert (DZF : ZP + 112 <= FA \/ FA + 472 <= ZP).
    { assert (P : forall x, ZP <= x < ZP + 112 -> ~ (FA <= x < FA + (sp - FA))).
      { intros x Hx. pose proof (proj1 (proj2 (bx_d_sZ v C x Hx))) as H. lia. }
      pose proof (ptw_iv ZP 112 FA (sp - FA) ltac:(lia) ltac:(lia) P). lia. }
    assert (AmF : amem_rng FA 472) by (clear - Am_F Fa1 Fa2; unfold amem_rng in *; lia).
    pose proof (bx_d_ZS v C) as DZS.
    pose proof HF as (F2 & F8 & F9 & F23 & F25 & F3 & F4). pose proof HV as (V27 & V18 & V21).
    pose proof HA as (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9 & A10 & A11 & A12 & A13 & A14).
    cbn [b_w bset_w b_i b_o] in A1, A2, A3, A4, A5, A6, A7, A8, A9, A10, A11, A12, A13, A14.
    pose proof (bm_fr _ _ _ _ HM) as Hfr.
    pose proof (bm_sh _ _ _ _ HM) as (_ & _ & ZS & ZZ & _).
    rewrite Z.shiftr_div_pow2 in G20 by lia.
    set (h := ir_hold (w_r w2)) in *.
    assert (C136 : cell s6a_segs M (FA + 136) 8 65535) by tj_fs.
    assert (C416 : cell s6a_segs M (FA + 416) 8 (S + 108)) by tj_fs.
    assert (W92 : forall x : word, S + 108 <= bv_unsigned x < S + 112 -> M x <> None)
      by (intros x Hx; apply (bm_map_S _ _ _ _ HM); lia).
    assert (HFA : 0 < FA < 2 ^ 59) by lia. assert (HS : 0 < S < 2 ^ 59) by lia.
    assert (HP : 0 <= W + ir_put (w_r w2) < 2 ^ 63) by lia.
    assert (HLF : 0 <= ir_left (w_r w2) < 2 ^ 64) by lia.
    destruct (Z.eqb_spec (Z.land h 65535) (Z.lxor (Z.shiftr h 16) 65535)) as [Eok|Ebad].
    - (* passed: the length store *)
      pose proof (proj1 (chk_iff h ltac:(lia)) Eok) as Hc.
      pose proof (Z.mod_pos_bound h (2 ^ 16) ltac:(lia)) as Hm16.
      pose proof (ibmem_lenst v C (bset_w bx w2) (sto_okw w2) I M (Z.land h 65535) HM
                    eq_refl eq_refl eq_refl eq_refl eq_refl) as HM1.
      rewrite land16 in HM1.
      set (M1 := wbytes M (zw (S + 108)) (Z_to_le_bytes 4 (h mod 2 ^ 16))) in *.
      assert (HM1' : IBMEM v (bput (bset_w bx (sto_okw w2)) (ir_put (w_r w2))) I M1).
      { replace (bput (bset_w bx (sto_okw w2)) (ir_put (w_r w2))) with (bset_w bx (sto_okw w2))
          by (symmetry; exact (bput_id (bset_w bx (sto_okw w2)))).
        exact HM1. }
      assert (EL : is_length (w_s (b_w (bset_w bx (sto_okw w2)))) = h mod 2 ^ 16)
        by (cbn [b_w bset_w sto_okw w_s wset_r wset_s iset_length is_length]; apply land16).
      assert (MF1 : ib_mframe v M M1) by (subst M1; mfr 3).
      destruct (Z.eq_dec (h mod 2 ^ 16) 0) as [Hz|Hnz].
      + (* length 0: the end *)
        destruct (sto_chk_ok0 M R FA S h (W + ir_put (w_r w2)) (ir_left (w_r w2)) RNG F9 V27 G20 F25 G22 HFA HS CS3
                    Hh HP HLF DS Am_S ZS C136 C416 C392 Rf Rs Rsh Hc Hz W92)
          as (R1 & MS1 & R1_12 & R1_19 & FR1).
        destruct (sto_end_step0 (bset_w bx (sto_okw w2)) (ir_put (w_r w2)) I R1 M1 HM1'
                    ltac:(unfold IBFIXL; keepr; exact HF)
                    ltac:(cbn [b_w bset_w sto_okw w_r wset_r wset_s irset_bits irset_hold ir_put]; exact R1_12)
                    ltac:(cbn [b_w bset_w sto_okw w_r wset_r wset_s irset_bits irset_hold ir_have]; keepr; exact V21)
                    ltac:(cbn [b_w bset_w sto_okw w_r wset_r wset_s irset_bits irset_hold ir_left]; exact R1_19)
                    eq_refl eq_refl
                    ltac:(cbn [b_w bset_w sto_okw w_r wset_r wset_s irset_bits irset_hold ir_put]; lia)
                    ltac:(cbn [b_w bset_w sto_okw w_r wset_r wset_s irset_bits irset_hold ir_left]; lia))
          as (R4 & M4 & MS4 & POST).
        exists R4, M4, pcb_disp. split; [exact (mstepsF_trans s6a_segs RNG _ _ _ MS1 MS4)|].
        cbv iota.
        rewrite (bwhile_done 65537 (bset_w bx (sto_okw w2))) by (rewrite EL; exact Hz).
        unfold ib_arm_post in POST |- *. destruct POST as (MF4 & POST). split; [|exact POST].
        exact (ib_mframe_trans v _ _ _ MF1 MF4).
      + (* the copy loop *)
        destruct (sto_chk_ok M R FA S h (W + ir_put (w_r w2)) (ir_left (w_r w2)) RNG F9 V27 G20 F25 G22 HFA HS CS3
                    Hh HP HLF DS Am_S ZS C136 C416 C392 Rf Rs Rsh AddrA.f_ib_out CP
                    ltac:(split; vm_compute; congruence) ltac:(lia) Hc Hnz ltac:(tj_fs) ltac:(tj_fs) W92)
          as (R1 & MS1 & R1_24 & R1_12 & R1_19 & R1_18 & R1_22 & R1_20 & FR1).
        assert (HS1 : SI v (bset_w bx (sto_okw w2))).
        { unfold SI. rewrite EL.
          cbn [b_w bset_w b_i b_o sto_okw w_s w_c w_r wset_s wset_r iset_length irset_bits irset_hold is_mode ir_hold
               ir_bits ir_have ir_put ir_left is_wsize is_window ir_next].
          split; [lia|]. split; [exact Hm|]. split; [reflexivity|]. split; [reflexivity|].
          split; [exact A1|]. split; [exact A2|]. split; [exact A3|]. split; [exact A4|].
          split; [exact A5|]. split; [exact A6|]. split; [exact A7|]. split; [exact A8|].
          split; [exact A9|]. split; [exact A10|]. split; [exact A11|]. split; [exact A12|].
          split; [exact A13 | exact A14]. }
        destruct (sto_loop v C RNG FP AMEMCPY (Z.to_nat (h mod 2 ^ 16)) 65537 (bset_w bx (sto_okw w2)) (ir_put (w_r w2)) I R1 M1
                    HM1' ltac:(unfold IBFIXL; keepr; exact HF)
                    ltac:(unfold STOREGS; rewrite EL;
                          cbn [b_w bset_w sto_okw w_r wset_r wset_s irset_bits irset_hold ir_put ir_have ir_left];
                          split; [exact R1_12|]; split; [keepr; exact V21|]; split; [exact R1_19|];
                          split; [exact R1_24|]; split; [exact R1_18|]; split; [exact R1_22 | exact R1_20])
                    ltac:(rewrite EL; subst M1; apply cell_write_same; lia) HS1
                    ltac:(rewrite EL; lia) ltac:(lia))
          as (R' & M' & pc' & MS' & POST).
        exists R', M', pc'. split; [exact (mstepsF_trans s6a_segs RNG _ _ _ MS1 MS')|].
        cbv iota.
        unfold ib_arm_post in POST |- *. destruct POST as (MF' & POST). split; [|exact POST].
        exact (ib_mframe_trans v _ _ _ MF1 MF').
    - (* "invalid stored block lengths", mode = BAD *)
      assert (Hc : Z.lxor (h / 2 ^ 16) (h mod 2 ^ 16) <> 65535)
        by (intros E; apply Ebad, (proj2 (chk_iff h ltac:(lia)) E)).
      pose proof (ibmem_sf v _ I M HM) as SF0. cbn [b_w bset_w] in SF0.
      destruct SF0 as (Smode & Slast & Sws & Swh & Swp & Swin & Stabs & Sarrs).
      destruct (sto_chk_bad M R FA S h (W + ir_put (w_r w2)) (ir_left (w_r w2)) RNG F9 V27 G20 F25 G22 HFA HS CS3
                  Hh HP HLF DS Am_S ZS C136 C416 C392 Rf Rs Rsh
                  ZP ltac:(lia) CZ3 DZS DZF Am_Z AmF Hc ltac:(tj_fs)
                  ltac:(apply (shz0_cell s6a_segs M ZP 112); [lia | lia | lia | exact ZZ | lia])
                  ltac:(tj_fs) ltac:(tj_fs)
                  ltac:(apply (shz0_cell s6a_segs M S 7176); [lia | lia | lia | exact ZS | lia])
                  ltac:(tj_fs) ltac:(tj_fs) ltac:(tj_fs)
                  ltac:(intros x Hx; apply (bm_map_Z _ _ _ _ HM); lia)
                  ltac:(intros x Hx; apply (bm_map_S _ _ _ _ HM); lia)
                  ltac:(intros x Hx; apply (bm_map_f _ _ _ _ HM); lia)
                  (fp_ZP v RNG FP) (fp_shZP v RNG FP C))
        as (R1 & MS1 & R1_19 & R1_12 & R1_22 & FR1).
      set (M1 := wbytes (wbytes M (zw (ZP + 48)) (Z_to_le_bytes 8 AddrA.d_infback____str__2)) (zw (S + 8))
                        (Z_to_le_bytes 4 BAD)).
      assert (HM1 : IBMEM v (bset_w (bset_w bx w2) (sto_badw w2)) I M1).
      { apply (ibmem_sstore v (bset_w bx w2) (sto_badw w2) I M M1 C HM).
        - intros x Hx; subst M1; repeat apply wbytes_grows; exact Hx.
        - subst M1. tj_ho.
        - cbn [sto_badw w_s wset_s wset_c]. unfold ib_sfields.
          cbn [iset_mode is_mode is_last is_wsize is_whave is_window]. subst M1.
          pose proof (bx_d_SW v C) as DSW. pose proof (bx_d_ZW v C) as DZW.
          split; [cthru|].
          split; [cthru|]. split; [cthru|]. split; [cthru|]. split; [cthru|]. split; [cellsthru|].
          split; [intros Hd; unfold BAD, LEN in Hd; lia|].
          apply (ibarrs_same v (w_s w2)); [reflexivity .. |]. arrs_w Sarrs.
        - exists AddrA.d_infback____str__2. subst M1. cthru.
        - reflexivity.
        - reflexivity.
        - reflexivity.
        - reflexivity. }
      (* zlib 1.4: the head writes left back to frame 392 (sto_chk_bad's last store) *)
      exists R1. eexists. exists pcb_disp. split; [exact MS1|].
      cbv iota.
      unfold ib_arm_post. cbn [b_w bset_w].
      split; [subst M1; s11_mf|].
      split; [reflexivity|]. split; [exists I; exact (ibmem_f400 v _ _ _ _ C HM1)|].
      split.
      { unfold IBHEAD. split.
        { unfold IBFIX. split; [keepr; exact F2|]. split; [keepr; exact F8|]. split; [keepr; exact F9|].
          split; [keepr; exact F23|]. split; [keepr; exact F25|]. split; [keepr; exact F3|].
          split; [keepr; exact F4 | exact R1_22]. }
        split; [keepr; exact G26 | cbn [sto_badw w_r wset_s wset_c]; exact R1_19]. }
      split.
      { unfold IBVARS, sto_badw. cbv zeta. cbn [w_r wset_s wset_c].
        split; [keepr; exact V27|]. split; [keepr; exact V18|]. split; [keepr; exact V21 | exact R1_12]. }
      cbn [sto_badw w_r wset_s wset_c]. apply cell_write_same; lia.
  Qed.
End Tail.
End FXG.
