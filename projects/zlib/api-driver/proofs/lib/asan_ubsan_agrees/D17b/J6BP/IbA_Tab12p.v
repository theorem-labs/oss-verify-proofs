(* ZIB_P, IbA_Tab12p (mmap-port): the P twin of               (       ): TABLE from the order loop's head on
   (tab_from_O, +0x314: the loop, the zero fill, the CODES table; BAD with a0 = mode), and the order loop up to a leave
   keeps the code lengths and the mode (model only). *)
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
  IbA_Tab1p IbA_Tab2p IbA_Tab3p IbA_Tab4p IbA_TabMp IbA_TabM2p IbA_TabM3p IbA_Tab6p IbA_Tab7p IbA_Tab8p
  IbA_Tab9p IbA_Tab10p IbA_Tab11p.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Strategy opaque [inflate_table].

(** the order loop up to a leave keeps the code lengths 3-bit and the mode (model only) *)
Lemma ll1_leave_keeps : forall (k : nat) (w wl : iw),
  lenlens_while1 k w = ALeave wl -> lens7 (w_s w) -> arr_len (is_lens (w_s w)) = 320 ->
  0 <= is_have (w_s w) -> is_ncode (w_s w) <= 19 -> 0 <= ir_bits (w_r w) ->
  lens7 (w_s wl) /\ arr_len (is_lens (w_s wl)) = 320 /\ is_ncode (w_s wl) = is_ncode (w_s w)
  /\ is_mode (w_s wl) = is_mode (w_s w).
Proof.
  induction k as [|k IH]; intros w wl HR HL HLl Hh Hnc Hb.
  { rewrite ll1_zero in HR. discriminate HR. }
  destruct (is_have (w_s w) <? is_ncode (w_s w)) eqn:Hlt.
  - destruct (NEEDBITS 3 w) as [[] w'| w' | rc w'] eqn:HN.
    + rewrite (ll1_trip0 k w w' Hlt HN) in HR.
      assert (Es : w_s w' = w_s w) by (destruct (needbits3_run_inv w w' Hb HN) as [-> | ->]; reflexivity).
      assert (Hh' : 0 <= is_have (w_s w') < 19) by (rewrite Es; apply Z.ltb_lt in Hlt; lia).
      destruct (lens7_ll1 w' ltac:(rewrite Es; exact HLl) Hh' ltac:(rewrite Es; exact HL)) as (HL' & HLl').
      destruct (IH (ll1_w w') wl HR HL' HLl' ltac:(unfold ll1_w; cbn [w_s is_have iset_have]; rewrite wrap32_mod;
                    pose proof (Z.mod_pos_bound (is_have (w_s w') + 1) (2 ^ 32) ltac:(lia)); lia)
                  ltac:(change (is_ncode (w_s (ll1_w w'))) with (is_ncode (w_s w')); rewrite Es; exact Hnc)
                  ltac:(unfold ll1_w; cbn [w_r ir_bits irset_bits irset_hold]; rewrite wrap32_mod;
                        pose proof (Z.mod_pos_bound (ir_bits (w_r w') - 3) (2 ^ 32) ltac:(lia)); lia))
        as (P1 & P2 & P3 & P4).
      change (is_ncode (w_s (ll1_w w'))) with (is_ncode (w_s w')) in P3.
      change (is_mode (w_s (ll1_w w'))) with (is_mode (w_s w')) in P4.
      rewrite Es in P3, P4. auto.
    + rewrite (ll1_leave0 k w w' Hlt HN) in HR. injection HR as <-.
      destruct (needbits3_leave_inv w w' Hb HN) as (-> & _ & _). auto.
    + exfalso. exact (needbits3_not_ret w rc w' Hb HN).
  - rewrite (ll1_exit0 k w Hlt) in HR. discriminate HR.
Qed.

Section FromO.
  Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.
  Variable v : ibcv.
  Hypothesis C : ibctx v.
  Hypothesis ITABLE : itable_run6p.

  (** from the order loop's head: the loop, the zero fill, the CODES table *)
  Lemma tab_from_O : forall (k : nat) (bx : ibst) (I0 : Z) (R : bvmap 5 word) (M : word -> option byte),
    olr v bx I0 R M -> is_ncode (w_s (b_w bx)) - is_have (w_s (b_w bx)) <= Z.of_nat k ->
    is_mode (w_s (b_w bx)) = TABLE -> mapped M (bc_sp v - IB_FRAME - 4096) 4096 ->
    lens7 (w_s (b_w bx)) -> arr_len (is_lens (w_s (b_w bx))) = 320 ->
    match abind (lenlens_while1 k) (fun _ => tab_z) (b_w bx) with
    | ARun true w1 => exists R1 M1, msteps DPImg.psegs (mkst R (zw tab_O) M s6p_rom) (mkst R1 (zw pcb_cl) M1 s6p_rom)
        /\ ib_mframe v M M1 /\ clr v (bset_w bx w1) I0 R1 M1
    | ARun false w1 => exists R1 M1, msteps DPImg.psegs (mkst R (zw tab_O) M s6p_rom) (mkst R1 (zw pcb_disp) M1 s6p_rom)
        /\ ib_mframe v M M1 /\ IBMEM v (bset_w bx w1) I0 M1 /\ IBFIX v R1 /\ IBVARS v w1 R1
        /\ getr R1 10 = zw (is_mode (w_s w1))
    | ALeave w1 => exists R1 M1, msteps DPImg.psegs (mkst R (zw tab_O) M s6p_rom) (mkst R1 (zw AddrP.f_ib_in) M1 s6p_rom)
        /\ ib_mframe v M M1 /\ oll v (bset_w bx w1) I0 R1 M1
    | ARet _ _ => False
    end.
  Proof.
    intros k bx I0 R M HO Hk Hmode Hcs HL7 HLl.
    pose proof HO as (HM & HF & HV & G11 & G10 & G8 & G25 & HT & Hh & Hnc & Hb & Hho & Hin).
    pose proof (tab_oloop v C k bx I0 R M HO Hk) as OL.
    unfold abind at 1.
    destruct (lenlens_while1 k (b_w bx)) as [[] w3 | wl | rc w3] eqn:E1; [| | exact OL].
    - destruct OL as (R2 & M2 & MS2 & MF2 & HX).
      cbv beta. rewrite tab_z_eq. unfold abind at 1.
      destruct (ll1_lens7 k (b_w bx) w3 E1 HL7 HLl ltac:(lia) ltac:(lia) ltac:(lia)) as (L7 & Ll & _).
      pose proof (tab_fill v C (bset_w bx w3) I0 R2 M2 HX L7 Ll) as FL. cbn [b_w bset_w] in FL.
      destruct (lenlens_while2 19 w3) as [[] w4 | wl2 | rc w4] eqn:E2; [| destruct FL | destruct FL].
      destruct FL as (R3 & M3 & MS3 & MF3 & HT3).
      assert (Hm4 : is_mode (w_s w4) = TABLE)
        by (rewrite (ll2_mode 19 w3 w4 E2), (ll1_mode k (b_w bx) w3 E1 ltac:(lia)); exact Hmode).
      assert (Hcs3 : mapped M3 (bc_sp v - IB_FRAME - 4096) 4096).
      { intros y Hy. destruct MF3 as (G3 & _). destruct MF2 as (G2 & _). apply G3, G2, Hcs, Hy. }
      destruct (tab_codes v C ITABLE (bset_w bx w4) I0 R3 M3 HT3 Hm4 Hcs3) as (TOk & TBad).
      cbn [b_w bset_w] in TOk, TBad.
      cbv beta.
      destruct (Z.eq_dec (it_ret (tab_itr w4)) 0) as [Ok|Bad].
      + rewrite (tab_it_ok w4 Ok).
        destruct (TOk Ok) as (R4 & M5 & MS4 & MF5 & CL).
        rewrite bset_w_twice in CL. cbn [b_w bset_w] in CL. unfold tab_okw in CL.
        exists R4, M5.
        split; [exact (msteps_trans DPImg.psegs _ _ _ MS2 (msteps_trans DPImg.psegs _ _ _ MS3 MS4))|].
        split; [eapply ib_mframe_trans; [exact MF2|]; eapply ib_mframe_trans; [exact MF3 | exact MF5]|].
        exact CL.
      + rewrite (tab_it_bad w4 Bad).
        destruct (TBad Bad) as (R4 & M5 & MS4 & MF5 & HMb & HFb & HVb & Gb10).
        rewrite bset_w_twice in HMb. cbn [b_w bset_w] in HMb. unfold tab_badw2 in HMb, HVb.
        exists R4, M5.
        split; [exact (msteps_trans DPImg.psegs _ _ _ MS2 (msteps_trans DPImg.psegs _ _ _ MS3 MS4))|].
        split; [eapply ib_mframe_trans; [exact MF2|]; eapply ib_mframe_trans; [exact MF3 | exact MF5]|].
        split; [exact HMb|]. split; [exact HFb|]. split; [exact HVb|].
        rewrite Gb10. reflexivity.
    - exact OL.
  Qed.
End FromO.
