(* ZIB_A, arm group TABLE (       ,           ): the ASan twin of                's tail, Tab12p and Tab13p's
   tab_from_X: TABLE from the counts to CODELENS' loop head, BAD, or in() asked from the order loop, composed from
   IbA_Tab12a (the counts), Tab9a (the order loop), Tab11a (the zero fill) and Tab13a (CODES). *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState Inftrees InftreesCoverage InflateFast InflateArms InfBack.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Segs6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6U Require Callee6i.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require ZArmsGen.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbCtx6a IbLib6a IbMem6a IbPull6a IbA_Tab0a IbA_TabMa IbA_TabM2a IbA_TabM3a IbA_TabM5a IbA_Tab10a IbA_Tab1a IbA_Tab2a IbA_Tab3a IbA_Tab4a IbA_Tab5a IbA_Tab6a IbA_Tab8a IbA_Tab9a IbA_Tab11a IbA_Tab12a IbA_TabIa IbA_FrSa IbA_Tab13a.
Import ListNotations.
Local Open Scope Z_scope.
#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Strategy opaque [inflate_table].

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

Section After.
  Variable v : ibcv.
  Hypothesis C : ibctx v.
  Variable RNG : footprint.
  Hypothesis FP : IBFP v RNG.
  Variable HP : (word -> option byte) -> Prop.
  Hypothesis HP_mf : forall M M', HP M -> ib_mframe v M M' -> HP M'.
  Context {SCR : franges}.
  Hypothesis ITC : itcall_ib v HP RNG SCR.
  Local Abbreviation FA := (fa_of (bc_sp v)).
  Local Abbreviation S := (bc_S v).

  (** from the order loop's exit: the zero fill and the CODES table *)
  Lemma tab_from_X : forall (bx : ibst) (I0 : Z) (R : bvmap 5 word) (M : word -> option byte),
    olx v bx I0 R M -> HP M -> is_mode (w_s (b_w bx)) = TABLE ->
    lens7 (w_s (b_w bx)) -> arr_len (is_lens (w_s (b_w bx))) = 320 ->
    257 <= is_nlen (w_s (b_w bx)) <= 286 -> 1 <= is_ndist (w_s (b_w bx)) <= 30 ->
    match tab_z (b_w bx) with
    | ARun true w1 => exists R1 M1, mstepsF s6a_segs RNG (mkst R (zw tab_X) M s6a_rom) (mkst R1 (zw tab_L) M1 s6a_rom)
        /\ ib_mframeS v SCR M M1 /\ clr v HP (bset_w bx w1) I0 R1 M1
    | ARun false w1 => exists R1 M1, mstepsF s6a_segs RNG (mkst R (zw tab_X) M s6a_rom) (mkst R1 (zw pcb_disp) M1 s6a_rom)
        /\ ib_mframeS v SCR M M1 /\ IBMEM v (bset_w bx w1) I0 M1 /\ HP M1 /\ IBHEAD v w1 R1 /\ IBVARS v w1 R1 /\ cell s6a_segs M1 (FA + 392) 8 (ir_left (w_r w1))
    | _ => False
    end.
  Proof.
    fp_ctx v C RNG FP.
    intros bx I0 R M HX HPM Hmode L7 Ll Hnl Hnd.
    rewrite tab_z_eq. unfold abind at 1.
    pose proof (tab_fill v C RNG FP bx I0 R M HX L7 Ll) as FL.
    destruct (lenlens_while2 19 (b_w bx)) as [[] w4 | wl2 | rc w4] eqn:E2; [| destruct FL | destruct FL].
    destruct FL as (R3 & M3 & MS3 & MF3 & HT3).
    assert (Hm4 : is_mode (w_s w4) = TABLE) by (rewrite (ll2_mode 19 (b_w bx) w4 E2); exact Hmode).
    destruct (ll2_counts 19 (b_w bx) w4 E2) as (Enl & End).
    destruct (tab_codes v C RNG FP HP HP_mf ITC (bset_w bx w4) I0 R3 M3 HT3 (HP_mf M M3 HPM MF3)
                ltac:(rewrite b_w_bset; exact Hm4) ltac:(rewrite b_w_bset, Enl; exact Hnl)
                ltac:(rewrite b_w_bset, End; exact Hnd)) as (TOk & TBad).
    rewrite b_w_bset in TOk, TBad.
    cbv beta.
    destruct (Z.eq_dec (Callee6i.it_ret (tab_itr w4)) 0) as [Ok|Bad].
    - rewrite (tab_it_ok w4 Ok).
      destruct (TOk Ok) as (R4 & M5 & MS4 & MF5 & CL).
      rewrite bset_w_twice in CL. unfold tab_okw in CL.
      exists R4, M5. split; [exact (mstepsF_trans s6a_segs RNG _ _ _ MS3 MS4)|].
      split; [exact (ib_mframeS_trans_l v SCR _ _ _ MF3 MF5)|]. exact CL.
    - rewrite (tab_it_bad w4 Bad).
      destruct (TBad Bad) as (R4 & M5 & MS4 & MF5 & HMb & HPb & HHb & HVb & HCb).
      rewrite bset_w_twice in HMb. unfold tab_badw2 in HMb, HHb, HVb, HCb.
      exists R4, M5. split; [exact (mstepsF_trans s6a_segs RNG _ _ _ MS3 MS4)|].
      split; [exact (ib_mframeS_trans_l v SCR _ _ _ MF3 MF5)|].
      split; [exact HMb|]. split; [exact HPb|]. split; [exact HHb|]. split; [exact HVb | exact HCb].
  Qed.

  (** from the order loop's head: the loop, the zero fill, the CODES table *)
  Lemma tab_from_O : forall (k : nat) (bx : ibst) (I0 : Z) (R : bvmap 5 word) (M : word -> option byte),
    olr v bx I0 R M -> HP M -> is_ncode (w_s (b_w bx)) - is_have (w_s (b_w bx)) <= Z.of_nat k ->
    is_mode (w_s (b_w bx)) = TABLE -> lens7 (w_s (b_w bx)) -> arr_len (is_lens (w_s (b_w bx))) = 320 ->
    257 <= is_nlen (w_s (b_w bx)) <= 286 -> 1 <= is_ndist (w_s (b_w bx)) <= 30 ->
    match abind (lenlens_while1 k) (fun _ => tab_z) (b_w bx) with
    | ARun true w1 => exists R1 M1, mstepsF s6a_segs RNG (mkst R (zw tab_O) M s6a_rom) (mkst R1 (zw tab_L) M1 s6a_rom)
        /\ ib_mframeS v SCR M M1 /\ clr v HP (bset_w bx w1) I0 R1 M1
    | ARun false w1 => exists R1 M1, mstepsF s6a_segs RNG (mkst R (zw tab_O) M s6a_rom) (mkst R1 (zw pcb_disp) M1 s6a_rom)
        /\ ib_mframeS v SCR M M1 /\ IBMEM v (bset_w bx w1) I0 M1 /\ HP M1 /\ IBHEAD v w1 R1 /\ IBVARS v w1 R1 /\ cell s6a_segs M1 (FA + 392) 8 (ir_left (w_r w1))
    | ALeave w1 => exists R1 M1, mstepsF s6a_segs RNG (mkst R (zw tab_O) M s6a_rom) (mkst R1 (zw AddrA.f_ib_in) M1 s6a_rom)
        /\ ib_mframe v M M1 /\ oll v (bset_w bx w1) I0 R1 M1 /\ HP M1
    | ARet _ _ => False
    end.
  Proof.
    fp_ctx v C RNG FP.
    intros k bx I0 R M HO HPM Hk Hmode HL7 HLl Hnl Hnd.
    pose proof HO as (HM & HF & HV & HT & CL & TF & Hlf & G19 & G22 & G25 & G27 & Hh & Hnc & Hb & Hho & Hin).
    pose proof (tab_oloop v C RNG FP k bx I0 R M HO Hk) as OL.
    unfold abind at 1.
    destruct (lenlens_while1 k (b_w bx)) as [[] w3 | wl | rc w3] eqn:E1; [| | exact OL].
    - destruct OL as (R2 & M2 & MS2 & MF2 & HX).
      cbv beta.
      destruct (ll1_lens7 k (b_w bx) w3 E1 HL7 HLl ltac:(lia) ltac:(lia) ltac:(lia)) as (L7 & Ll & _).
      destruct (ll1_counts k (b_w bx) w3 E1 ltac:(lia)) as (Enl & End).
      pose proof (tab_from_X (bset_w bx w3) I0 R2 M2 HX (HP_mf M M2 HPM MF2)
                    ltac:(rewrite b_w_bset, (ll1_mode k (b_w bx) w3 E1 ltac:(lia)); exact Hmode)
                    ltac:(rewrite b_w_bset; exact L7) ltac:(rewrite b_w_bset; exact Ll)
                    ltac:(rewrite b_w_bset, Enl; exact Hnl) ltac:(rewrite b_w_bset, End; exact Hnd)) as FX.
      rewrite b_w_bset in FX.
      destruct (tab_z w3) as [[] w4 | w4 | rc w4]; [| | destruct FX | destruct FX].
      + destruct FX as (R4 & M4 & MS4 & MF4 & CL4). rewrite bset_w_twice in CL4. exists R4, M4.
        split; [exact (mstepsF_trans s6a_segs RNG _ _ _ MS2 MS4)|].
        split; [exact (ib_mframeS_trans_l v SCR _ _ _ MF2 MF4) | exact CL4].
      + destruct FX as (R4 & M4 & MS4 & MF4 & HM4 & P4). rewrite bset_w_twice in HM4. exists R4, M4.
        split; [exact (mstepsF_trans s6a_segs RNG _ _ _ MS2 MS4)|].
        split; [exact (ib_mframeS_trans_l v SCR _ _ _ MF2 MF4)|]. split; [exact HM4 | exact P4].
    - destruct OL as (R2 & M2 & MS2 & MF2 & HL). exists R2, M2.
      split; [exact MS2|]. split; [exact MF2|]. split; [exact HL | exact (HP_mf M M2 HPM MF2)].
  Qed.

  (** NEEDBITS(14) done (tab_E, +0x518 at zlib 1.4): the counts, the order loop, the zero fill, CODES. At 1.4 (            
                ) the entry's facts are IbA_Tab12a.tab_t14's: IBVARS3, x26 = in(), x20 = (S + 108) >> 3, left / s4's
      spill / put in frames 392 / 240 / 296 *)
  Lemma tab_after : forall (bx : ibst) (I0 : Z) (R : bvmap 5 word) (M : word -> option byte),
    IBMEM v bx I0 M -> HP M -> IBFIX v R -> IBVARS3 (b_w bx) R ->
    getr R 26 = zw AddrA.f_ib_in -> getr R 20 = zw (Z.shiftr (S + 108) 3) ->
    cell s6a_segs M (FA + 392) 8 (ir_left (w_r (b_w bx))) -> cell s6a_segs M (FA + 240) 8 (Z.shiftr (S + 108) 3) ->
    cell s6a_segs M (FA + 296) 8 (bc_W v + ir_put (w_r (b_w bx))) ->
    0 <= ir_left (w_r (b_w bx)) < 2 ^ 63 ->
    14 <= ir_bits (w_r (b_w bx)) < 64 -> 0 <= ir_hold (w_r (b_w bx)) < 2 ^ ir_bits (w_r (b_w bx)) ->
    (forall j, 0 <= j < ir_have (w_r (b_w bx)) ->
          0 <= arr_get (ic_input (w_c (b_w bx))) (ir_next (w_r (b_w bx)) + j) < 256) ->
    is_mode (w_s (b_w bx)) = TABLE ->
    match tab_chk (tab_hw (b_w bx)) with
    | ARun true w1 => exists R1 M1, mstepsF s6a_segs RNG (mkst R (zw tab_E) M s6a_rom) (mkst R1 (zw tab_L) M1 s6a_rom)
        /\ ib_mframeS v SCR M M1 /\ clr v HP (bset_w bx w1) I0 R1 M1
    | ARun false w1 => exists R1 M1, mstepsF s6a_segs RNG (mkst R (zw tab_E) M s6a_rom) (mkst R1 (zw pcb_disp) M1 s6a_rom)
        /\ ib_mframeS v SCR M M1 /\ IBMEM v (bset_w bx w1) I0 M1 /\ HP M1 /\ IBHEAD v w1 R1 /\ IBVARS v w1 R1 /\ cell s6a_segs M1 (FA + 392) 8 (ir_left (w_r w1))
    | ALeave w1 => exists R1 M1, mstepsF s6a_segs RNG (mkst R (zw tab_E) M s6a_rom) (mkst R1 (zw AddrA.f_ib_in) M1 s6a_rom)
        /\ ib_mframe v M M1 /\ oll v (bset_w bx w1) I0 R1 M1 /\ HP M1
    | ARet _ _ => False
    end.
  Proof.
    fp_ctx v C RNG FP.
    intros bx I0 R M HM HPM HF HV G26 G20 CL C240 CP Hlf Hb Hh Hin Hmode.
    destruct (tab_t14 v C RNG FP bx I0 R M HM HF HV G26 G20 CL C240 CP Hlf Hb Hh Hin) as (TB & TO).
    set (w := b_w bx) in *.
    destruct (hw_vals w ltac:(lia) ltac:(lia)) as (Enl & End & Enc & Eh & Eb).
    destruct ((286 <? is_nlen (w_s (tab_hw w))) || (30 <? is_ndist (w_s (tab_hw w)))) eqn:Hck.
    - rewrite (tab_chk_bad _ Hck).
      destruct (TB eq_refl) as (R1 & M1 & MS & MF & HM1 & HH1 & HV1 & HC1).
      exists R1, M1. split; [exact MS|]. split; [exact (ib_mframeS_of v SCR _ _ MF)|]. split; [exact HM1|].
      split; [exact (HP_mf M M1 HPM MF) | split; [exact HH1 | split; [exact HV1 | exact HC1]]].
    - rewrite (tab_chk_ok _ Hck).
      destruct (TO eq_refl) as (R1 & M1 & MS & MF & HO).
      assert (Hok : is_nlen (w_s (tab_hw w)) <= 286 /\ is_ndist (w_s (tab_hw w)) <= 30).
      { apply Bool.orb_false_iff in Hck. destruct Hck as [H1 H2]. apply Z.ltb_ge in H1. apply Z.ltb_ge in H2. lia. }
      pose proof (Z.mod_pos_bound (ir_hold (w_r w)) (2 ^ 5) ltac:(lia)).
      assert (B10 : 0 <= ir_hold (w_r w) mod 2 ^ 10 / 2 ^ 5).
      { apply Z.div_pos; [apply Z.mod_pos_bound | ]; lia. }
      pose proof (bm_arrs _ _ _ _ HM) as (Ll & _).
      pose proof (tab_from_O 19 (bset_w bx (tab_h0 (tab_hw w))) I0 R1 M1 HO (HP_mf M M1 HPM MF)
                    ltac:(rewrite b_w_bset; cbn [tab_h0 w_s wset_s is_have iset_have is_ncode]; rewrite Enc;
                          pose proof (Z.mod_pos_bound (ir_hold (w_r w)) (2 ^ 14) ltac:(lia));
                          assert (0 <= ir_hold (w_r w) mod 2 ^ 14 / 2 ^ 10 < 16)
                            by (split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]);
                          change (Z.of_nat 19) with 19; lia)
                    ltac:(rewrite b_w_bset; exact Hmode)
                    ltac:(rewrite b_w_bset; unfold lens7; intros j Hj; change (is_have (w_s (tab_h0 (tab_hw w)))) with 0 in Hj;
                          lia)
                    ltac:(rewrite b_w_bset; exact Ll)
                    ltac:(rewrite b_w_bset; change (is_nlen (w_s (tab_h0 (tab_hw w)))) with (is_nlen (w_s (tab_hw w)));
                          rewrite Enl in Hok |- *; lia)
                    ltac:(rewrite b_w_bset; change (is_ndist (w_s (tab_h0 (tab_hw w)))) with (is_ndist (w_s (tab_hw w)));
                          rewrite End in Hok |- *; lia)) as FO.
      rewrite b_w_bset in FO.
      destruct (abind (lenlens_while1 19) (fun _ => tab_z) (tab_h0 (tab_hw w))) as [[] w5 | w5 | rc w5];
        [| | | exact FO].
      + destruct FO as (R5 & M5 & MS5 & MF5 & CL5). rewrite bset_w_twice in CL5. exists R5, M5.
        split; [exact (mstepsF_trans s6a_segs RNG _ _ _ MS MS5)|].
        split; [exact (ib_mframeS_trans_l v SCR _ _ _ MF MF5) | exact CL5].
      + destruct FO as (R5 & M5 & MS5 & MF5 & HM5 & P5). rewrite bset_w_twice in HM5. exists R5, M5.
        split; [exact (mstepsF_trans s6a_segs RNG _ _ _ MS MS5)|].
        split; [exact (ib_mframeS_trans_l v SCR _ _ _ MF MF5)|]. split; [exact HM5 | exact P5].
      + destruct FO as (R5 & M5 & MS5 & MF5 & HL5 & HP5). rewrite bset_w_twice in HL5. exists R5, M5.
        split; [exact (mstepsF_trans s6a_segs RNG _ _ _ MS MS5)|].
        split; [eapply (ib_mframe_trans v); [exact MF | exact MF5]|]. split; [exact HL5 | exact HP5].
  Qed.
End After.
End FXG.
