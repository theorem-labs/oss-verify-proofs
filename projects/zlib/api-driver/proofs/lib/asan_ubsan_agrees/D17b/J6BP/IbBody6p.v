(* ZIB_P, P-TOP (g-residue): the P twin of             (       ). inflateBack's loop then inf_leave (IbLoop6p.ib_loop,
   IbLeaveF6p.leave_full_noout / out), from an arm's entry to the return to the caller, with what the caller's post
   needs: the registers, the memory before inf_leave (the walk's relation at the loop's end) and inf_leave's few stores
   (strm next_in / avail_in, out()'s counters in the ctx). LEN's and TABLE's arms are Section hypotheses (IbLoop6p). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState InflateArms InfBack InflateInv
  InfBackMu InfBackX InfBackO InfBackFuelInst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require DPImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P Require Import Segs6p Callee6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflRod6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require ZArmsGen.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6BP Require Import IbCtx6p IbLib6p IbArmL6p IbA_Stored4p IbLeaveF6p IbLoop6p.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Section Body.
  Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.
  Variable v : ibcv.
  Hypothesis C : ibctx v.

  (** the next pointer as one 64-bit value: with input left it lies in a buffer; with none, I0 is moved so it does *)
  Lemma ibmem_rebase : forall (b : ibst) (I0 : Z) (M : word -> option byte),
    IBMEM v b I0 M -> exists I0', IBMEM v b I0' M /\ 0 <= I0' + ir_next (w_r (b_w b)) < 2 ^ 64.
  Proof.
    intros b I0 M HM.
    pose proof C as C'.
    destruct C' as [_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ CI _ _ _ _ _ _ _ _ _ NI _ _ _ _ _ _].
    destruct CI as (CI1 & CI2 & CI3). destruct NI as (NI1 & NI2 & NI3 & NI4).
    destruct HM as [Mrod Mmode Mlast Mws Mwh Mwin Mwc Min Mnx Mrng Mctx Minp Mzs Mtab Mfr MmF MmZ MmS MmW MmC Marr].
    destruct Mrng as (Mrng0 & Mrng1).
    destruct Mrng1 as [H0 | [Hr | Hr]].
    - set (nx := ir_next (w_r (b_w b))) in *.
      exists ((I0 + nx) mod 2 ^ 64 - nx). split; [| replace ((I0 + nx) mod 2 ^ 64 - nx + nx) with ((I0 + nx) mod 2 ^ 64)
                                                     by lia; apply Z.mod_pos_bound; lia].
      refine (IBM v b _ M Mrod Mmode Mlast Mws Mwh Mwin Mwc _ _ (conj Mrng0 (or_introl H0)) Mctx Minp Mzs Mtab Mfr MmF MmZ
                MmS MmW MmC Marr).
      + rewrite H0. intros j Hj. exfalso. lia.
      + apply (cell_mod DPImg.psegs M _ 8 (I0 + nx)); [exact Mnx|]. fold nx.
        replace ((I0 + nx) mod 2 ^ 64 - nx + nx) with ((I0 + nx) mod 2 ^ 64) by lia.
        change (8 * Z.of_nat 8) with 64. apply Z.mod_mod. lia.
    - exists I0. split; [| lia].
      exact (IBM v b I0 M Mrod Mmode Mlast Mws Mwh Mwin Mwc Min Mnx (conj Mrng0 (or_intror (or_introl Hr))) Mctx Minp Mzs
               Mtab Mfr MmF MmZ MmS MmW MmC Marr).
    - exists I0. split; [| lia].
      exact (IBM v b I0 M Mrod Mmode Mlast Mws Mwh Mwin Mwc Min Mnx (conj Mrng0 (or_intror (or_intror Hr))) Mctx Minp Mzs
               Mtab Mfr MmF MmZ MmS MmW MmC Marr).
  Qed.

  Hypothesis MEMCPY : memcpy_run6p.
  Hypothesis WN32 : bc_WN v = 32768.
  Hypothesis XINV : back_step_xinv_stmt.
  (* BK_OUT (model only): the state a step leaves with *)
  Hypothesis XOUT : back_step_oinv_stmt.
  Hypothesis LEN_ARM : forall (b : ibst) (I0 : Z) (R : bvmap 5 word) (M : word -> option byte),
    IBMEM v b I0 M -> IBFIX v R -> IBVARS v (b_w b) R -> is_mode (w_s (b_w b)) = LEN ->
    bk_finv b -> bk_xinv b -> mapped M (bc_sp v - IB_FRAME - 4096) 4096 ->
    exists R' M' pc', msteps DPImg.psegs (mkst R (zw (pcb_arm LEN)) M s6p_rom) (mkst R' (zw pc') M' s6p_rom)
      /\ ib_arm_post v (back_step ZArmsGen.ib_in ZArmsGen.ib_out b) M R' M' pc'.
  Hypothesis TAB_STEP : forall (b : ibst) (I0 : Z) (R : bvmap 5 word) (M : word -> option byte),
    IBMEM v b I0 M -> IBFIX v R -> IBVARS v (b_w b) R -> is_mode (w_s (b_w b)) = TABLE ->
    0 <= ir_bits (w_r (b_w b)) < 64 -> 0 <= ir_hold (w_r (b_w b)) < 2 ^ ir_bits (w_r (b_w b)) ->
    SA v b -> mapped M (bc_sp v - IB_FRAME - 4096) 4096 -> snd (ZArmsGen.ib_in (b_i b)) = [] ->
    exists R' M' pc', msteps DPImg.psegs (mkst R (zw (pcb_arm TABLE)) M s6p_rom) (mkst R' (zw pc') M' s6p_rom)
      /\ ib_arm_postL v (back_step ZArmsGen.ib_in ZArmsGen.ib_out b) M R' M' pc'.

  Lemma ib_body : forall (n : nat) (F : Z) (b : ibst) (I0 : Z) (R : bvmap 5 word) (M : word -> option byte),
    ib_inv v b I0 R M -> back_mu b < Z.of_nat n -> Z.of_nat n <= F ->
    exists R' M' Mp b' I1,
      msteps DPImg.psegs (mkst R (zw (pcb_arm (is_mode (w_s (b_w b))))) M s6p_rom) (mkst R' (getr (bc_R0 v) 1) M' s6p_rom)
      /\ back_loop ZArmsGen.ib_in ZArmsGen.ib_out F b = b'
      /\ ib_mframe v M Mp /\ IBMEM v b' I1 Mp /\ bk_oinv b'
      /\ getr R' 10 = zw (ir_ret (w_r (b_w (back_leave ZArmsGen.ib_out b'))))
      /\ getr R' 2 = zw (bc_sp v) /\ ibsaved_ok v R'
      /\ getr R' 3 = getr (bc_R0 v) 3 /\ getr R' 4 = getr (bc_R0 v) 4
      /\ cell DPImg.psegs M' (bc_CP v + 16) 8 (ZArmsGen.ibo_total (b_o (back_leave ZArmsGen.ib_out b')))
      /\ cell DPImg.psegs M' (bc_CP v + 24) 8 (ZArmsGen.ibo_calls (b_o (back_leave ZArmsGen.ib_out b')))
      /\ cell DPImg.psegs M' (bc_CP v + 32) 4 (ZArmsGen.ibo_stopped (b_o (back_leave ZArmsGen.ib_out b')))
      /\ cell DPImg.psegs M' (bc_CP v + 40) 8 (ZArmsGen.ibo_h (b_o (back_leave ZArmsGen.ib_out b')))
      /\ (forall x : word, ~ (bc_CP v + 16 <= bv_unsigned x < bc_CP v + 36) ->
            ~ (bc_CP v + 40 <= bv_unsigned x < bc_CP v + 48) -> ~ (bc_ZP v <= bv_unsigned x < bc_ZP v + 12) ->
            M' x = Mp x).
  Proof.
    intros n F b I0 R M HI Hmu HF.
    destruct (ib_loop v C MEMCPY WN32 XINV LEN_ARM TAB_STEP n F b I0 R M HI Hmu HF)
      as (R1 & M1 & bp & b' & MS1 & MF1 & EL & Fbp & Xbp & EBp & (I1 & HM1) & HF1 & HV1 & G25 & G8).
    pose proof (XOUT bp b' Fbp Xbp EBp) as O.
    pose proof O as (Ows & Ol & Oc & Oh & Owb & _).
    destruct (ibmem_rebase b' I1 M1 HM1) as (I2 & HM2 & Hnx).
    pose proof C as C'.
    destruct C' as [_ _ CZ _ CC _ _ _ _ _ _ DZC _ _ _ _ CI _ _ _ _ _ _ _ _ _ NI _ _ _ _ _ _].
    destruct CI as (CI1 & CI2 & CI3). destruct NI as (NI1 & NI2 & NI3 & NI4).
    destruct CZ as (CZ1 & CZ2 & CZ3). destruct CC as (CC1 & CC2 & CC3).
    pose proof HM2 as HM2'. destruct HM2' as [_ _ _ _ _ _ _ _ _ (Hv0 & Hv1) Mctx _ _ _ _ _ _ _ _ _ _].
    assert (Hhv31 : 0 <= ir_have (w_r (b_w b')) < 2 ^ 31).
    { split; [lia|]. destruct Hv1 as [H0|[Hr|Hr]]; [clear - H0 Hv0; lia | clear - Hr Hv0 NI3; lia | clear - Hr Hv0 CI3; lia]. }
    clear Hv1.
    destruct (Z_lt_le_dec (ir_left (w_r (b_w b'))) (is_wsize (w_s (b_w b')))) as [Lt | Ge].
    - (* out() of the written part *)
      destruct (Oc Lt) as (Ot & Oca).
      destruct (leave_full_out v C b' I2 R1 M1 HM2 HF1 HV1 G25 G8 ltac:(lia) ltac:(rewrite WN32; lia) Hhv31 Hnx Ot
                  ltac:(unfold DslZlib.IB_OUT_MAX in *; lia) Oh ltac:(intros j Hj; apply Owb))
        as (R' & M' & MS2 & R10 & R2 & SV & G3 & G4 & Ct & Cc & Cs & Ch & AG).
      exists R', M', M1, b', I2.
      split; [exact (msteps_trans DPImg.psegs _ _ _ MS1 MS2)|]. split; [exact EL|]. split; [exact MF1|].
      split; [exact HM2|]. split; [exact O|]. split; [exact R10|]. split; [exact R2|]. split; [exact SV|]. split; [exact G3|]. split; [exact G4|].
      split; [exact Ct|]. split; [exact Cc|]. split; [exact Cs|]. split; [exact Ch | exact AG].
    - (* nothing to hand out *)
      destruct (leave_full_noout v C b' I2 R1 M1 HM2 HF1 HV1 G25 ltac:(lia) ltac:(lia) Hhv31 Hnx)
        as (R' & M' & MS2 & EBL & R10 & R2 & SV & G3 & G4 & AG).
      destruct Mctx as (_ & _ & _ & Ctot & Ccal & Cstp & Chh).
      assert (AZ : agree_out [(bc_ZP v, 12)] M1 M').
      { intros x Hx. apply AG. intros Hin. apply Hx. cbn [in_franges]. lia. }
      assert (DC : forall a (w : nat), bc_CP v <= a -> a + Z.of_nat w <= bc_CP v + 48 -> disj_franges [(bc_ZP v, 12)] a (Z.of_nat w))
        by (intros a w H1 H2 x Hx Hin; cbn [in_franges] in Hin; lia).
      exists R', M', M1, b', I2. rewrite EBL.
      split; [exact (msteps_trans DPImg.psegs _ _ _ MS1 MS2)|]. split; [exact EL|]. split; [exact MF1|].
      split; [exact HM2|]. split; [exact O|]. split; [exact R10|]. split; [exact R2|]. split; [exact SV|]. split; [exact G3|]. split; [exact G4|].
      split; [eapply cell_agree_out; [exact AZ | apply DC; cbn; lia | lia | cbn; lia | exact Ctot]|].
      split; [eapply cell_agree_out; [exact AZ | apply DC; cbn; lia | lia | cbn; lia | exact Ccal]|].
      split; [eapply cell_agree_out; [exact AZ | apply DC; cbn; lia | lia | cbn; lia | exact Cstp]|].
      split; [eapply cell_agree_out; [exact AZ | apply DC; cbn; lia | lia | cbn; lia | exact Chh]|].
      intros x _ _ Hx. exact (AG x Hx).
  Qed.
End Body.
