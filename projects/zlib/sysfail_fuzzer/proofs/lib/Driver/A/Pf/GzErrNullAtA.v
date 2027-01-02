(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import PropExec MState Mem Cells Step Frame Exec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem MonadX Bytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ShadowA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg GzHandleSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP GzOpenS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Monad AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState DslZlibS ZHooksS GzErrorS LibBlkMapA GzStateBlkA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ABase AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require ImplA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require StackA ShadowWrA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzCallA GzStateA GzOpenSA GzStateKeepA GzDpostSeqA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require ZliftSKitA ZliftSKitF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzCloseCalleeSA GzHandleSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzCloseCalleeAtSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
#[local] Ltac zs_wrap e ::= rewrite (unsigned_lit_wrap e).
#[local] Ltac zs_wrap_in e H ::= rewrite (unsigned_lit_wrap e) in H.
#[local] Ltac zs_idioms ::=
  match goal with
  | |- context [Z_to_bv 64 (?e mod 18446744073709551616)%Z] => rewrite (Z_to_bv_mod64 e)
  | |- context [Z_to_bv 64 (?e mod 2^64)%Z] => rewrite (Z_to_bv_mod64 e)
  | |- context [Z.shiftr ((Z.shiftl ?x ?k) mod 2^64) ?k] =>
      rewrite (zb_shl_shr x k) by (first [lia | zrange_nonneg])
  end.
#[local] Ltac zs_idioms_in H ::=
  match type of H with
  | context [Z_to_bv 64 (?e mod 18446744073709551616)%Z] => rewrite (Z_to_bv_mod64 e) in H
  | context [Z_to_bv 64 (?e mod 2^64)%Z] => rewrite (Z_to_bv_mod64 e) in H
  | context [Z.shiftr ((Z.shiftl ?x ?k) mod 2^64) ?k] =>
      rewrite (zb_shl_shr x k) in H by (first [lia | zrange_nonneg])
  end.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation astateA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.astate.
#[local] Abbreviation PStateA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.PStateA.
#[local] Abbreviation footprint := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint.
#[local] Abbreviation alayout := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.alayout.
#[local] Abbreviation ablock := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablock.
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation DSA := (DState.dstate aptrA DslZlibS.zt DslZlibS.zobj).




Module GzeThen.
  Import OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.ITree.
  Import OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ITreeAU2.
  Import OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.ITree.Exc.
  Lemma implF_thenE : forall {node A : Type} segs at_node fstep RNG (t : itree node (exc A))
      (Q Q' : exc A -> footprint -> machine_state -> Prop) ms,
    implF segs at_node fstep RNG t Q ms ->
    (forall r RNG' ms', Q r RNG' ms' -> evtF segs RNG' (Q' r RNG') ms') ->
    implF segs at_node fstep RNG t Q' ms.
  Proof.
    intros node A segs at_node fstep RNG t. revert RNG. induction t as [r|n k IH]; intros RNG Q Q' ms H K.
    - cbn in H |- *. eapply evtF_cut; [exact H|]. intros ms' H'. exact (K _ _ _ H').
    - cbn in H |- *. eapply evtF_mono; [exact H|]. intros ms1 [Hat Hk]. split; [exact Hat|].
      intros rsp RNG' HF. exact (IH rsp RNG' Q Q' _ (Hk rsp RNG' HF) K).
  Qed.
End GzeThen.


Lemma word_of_unsignedE : forall (a : word) p, bv_unsigned a = p -> a = Z_to_bv 64 p.
Proof. intros a p H. rewrite <- H. symmetry. apply Z_to_bv_bv_unsigned. Qed.




Local Lemma shr3_offE : forall x k r, x mod 8 = 0 -> 0 <= x -> 0 <= k -> 0 <= r < 8 ->
  Z.shiftr (x + (8 * k + r)) 3 = Z.shiftr x 3 + k.
Proof.
  intros x k r Hm Hx Hk Hr. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia.
Qed.

Local Lemma zeros_nthE : forall (n : nat) i, (i < n)%nat -> nth_error (repeat (Z_to_bv 8 0) n) i = Some (Z_to_bv 8 0).
Proof. intros n i H. apply nth_error_repeat. exact H. Qed.



Local Ltac vsh x c SV ESV :=
  let k := eval vm_compute in (c / 8) in
  let r := eval vm_compute in (c mod 8) in
  replace (Z.shiftr (x + c) 3) with (Z.shiftr x 3 + k) by (rewrite <- (shr3_offE x k r) by lia; reflexivity);
  replace (Z.shiftr x 3 + k + SHB) with (SV + k) by (unfold id in ESV; lia).


Local Ltac shz_rd H k :=
  lazymatch type of H with u8ro ?segs ?m ?B (repeat (Z_to_bv 8 0) ?n) =>
    let RD := fresh "RD" in
    pose proof (u8ro_read segs m B (repeat (Z_to_bv 8 0) n) k (Z_to_bv 8 0) (wa (B + k)) H
                  (zeros_nthE n (Z.to_nat k) ltac:(lia)) ltac:(lia) eq_refl) as RD
  end.

Section GzErrNullWalkA.
  Context {rc : runConstT}.


  Lemma implMDA_prefixE : forall {A} RNG (c : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Monad.M PStateA A) s Q ms,
    ExecF.evtF psegsAS RNG (fun ms' => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.ImplA.implMDA RNG c s Q ms') ms -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.ImplA.implMDA RNG c s Q ms.
  Proof.
    intros A RNG c s Q ms H. rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ZliftSKitA.implMDA_is_implMF.
    eapply ZliftSKitF.implMF_evt; [exact H|]. intros ms' H'. rewrite <- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ZliftSKitA.implMDA_is_implMF. exact H'.
  Qed.


  Lemma implMDA_thenE : forall {A} RNG (c : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Monad.M PStateA A) s
      (Q Q' : A -> PStateA -> footprint -> machine_state -> Prop) ms,
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.ImplA.implMDA RNG c s Q ms ->
    (forall a s' RNG' ms', Q a s' RNG' ms' -> ExecF.evtF psegsAS RNG' (Q' a s' RNG') ms') ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.ImplA.implMDA RNG c s Q' ms.
  Proof.
    intros A RNG c s Q Q' ms H K. rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ZliftSKitA.implMDA_is_implMF in *. unfold ZliftSKitF.implMF in *.
    eapply GzeThen.implF_thenE; [exact H|]. intros r RNG' ms'.
    destruct r as [|p]; cbn; intros HQ; [apply ExecF.evtF_done; exact HQ | exact (K _ _ _ _ HQ)].
  Qed.





  Lemma gze_null_walkA : forall (RNG : footprint) (Q : machine_state -> Prop)
      (ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (F : bvmap 5 word) (fc : bv 32) (m : mem) (lo p e : Z),
    0 < p -> p + 248 <= 2 ^ 64 -> - 2 ^ 31 <= e < 2 ^ 31 ->
    rw_cells psegsAS m (p + 120) [C4 (Z_to_bv 64 e)] -> rw_cells psegsAS m (p + 128) [C8 (Z_to_bv 64 0)] ->
    mem_inv psegsAS m -> stk psegsAS m lo (bv_unsigned sp) -> lo + 80 <= bv_unsigned sp -> ATOP <= lo ->
    rng RNG lo (bv_unsigned sp - lo) -> rng RNG AddrAS.img_lo (AddrAS.img_hi - AddrAS.img_lo) ->
    shbase_ok psegsAS m -> gz_blkA m p -> gz_fpA RNG p ->
    (p + 248 <= bv_unsigned sp - 80 \/ bv_unsigned sp <= p) ->
    (forall (a0' a1' a2' a3' a4' : word) (m' : mem),
       munch [(bv_unsigned sp - 80, bv_unsigned sp); (p + 120, p + 124); (p + 128, p + 136)] m m' ->
       wmono psegsAS m m' -> mem_inv psegsAS m' -> stk psegsAS m' lo (bv_unsigned sp) ->
       rw_cells psegsAS m' (p + 120) [C4 (Z_to_bv 64 0)] -> rw_cells psegsAS m' (p + 128) [C8 (Z_to_bv 64 0)] ->
       evtF psegsAS RNG Q
         (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0' a1' a2' a3' a4' a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom psegsAS))) ->
    evtF psegsAS RNG Q
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 p) (Z_to_bv 64 0) (Z_to_bv 64 0) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6
               s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 AddrAS.f_gz_error) fc None m (seg_rom psegsAS)).
  Proof.
    intros until e. intros Hp Hp2 Her C120 C128 MI ST LO LOA FSTK FIMG (GOT & SHV) (AL & SZ & RV) (FP & FPS) SEP K.
    pose proof (@ATOP_lo rc) as ALO. pose proof ST as (LO0 & SPH & _).
    pose proof (munch_refl [(bv_unsigned sp - 80, bv_unsigned sp); (p + 120, p + 124); (p + 128, p + 136)] m) as MU.
    pose proof (wmono_refl psegsAS m) as WM.
    unfold A_SHGOT, A_SHVAR in GOT, SHV.
    pose proof (nshz_248 p ltac:(lia) AL) as N31.
    unfold shz0 in SZ. rewrite N31 in SZ. unfold shadow_of in SZ.
    rewrite N31 in FPS. unfold shadow_of in FPS. change (Z.of_nat 31) with 31 in FPS.
    assert (HN31 : Z.of_nat (length (repeat (Z_to_bv 8 0) 31)) = 31) by (rewrite repeat_length; reflexivity).
    assert (SV1 : Z.shiftr p 3 + SHB + 31 <= bv_unsigned sp - 80).
    { unfold amem_rng, SHB, HIGHMEM_LO in *. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      Z.div_mod_to_equations. lia. }
    assert (SV0 : 0 <= Z.shiftr p 3 + SHB) by (unfold SHB; rewrite Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia).
    assert (SVP : Z.shiftr p 3 + SHB + 31 <= p \/ p + 248 <= Z.shiftr p 3 + SHB).
    { unfold amem_rng, SHB, HIGHMEM_LO in *. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      Z.div_mod_to_equations. lia. }
    set (SV := Z.shiftr p 3 + SHB) in *. assert (ESV : id (SV = Z.shiftr p 3 + SHB)) by reflexivity. clearbody SV.

    zstep. carve_frame 80%nat ST. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.

    zstep. zstep. zstep. zstep.

    zstep. zstep. zstep. vsh p 128 SV ESV. shz_rd SZ 16. zstep. zstep. if_false.

    zstep. zstep. zstep. if_true.

    zstep. zstep. vsh p 120 SV ESV. shz_rd SZ 15. zstep. zstep. if_false. zstep. zstep.

    zstep. if_false. zstep. if_true.

    zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. release_frame FR ST (bv_unsigned sp). zstep. zstep.
    eapply K; [exact MU | exact WM | exact MI | exact ST | assumption | assumption].
  Qed.





  Lemma gze_kept_walkA : forall (RNG : footprint) (Q : machine_state -> Prop)
      (ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (F : bvmap 5 word) (fc : bv 32) (m : mem) (lo p ma : Z),
    0 < p -> p + 248 <= 2 ^ 64 -> ma <> 0 -> 0 <= ma < 2 ^ 64 ->
    rw_cells psegsAS m (p + 120) [C4 (Z_to_bv 64 (-4))] -> rw_cells psegsAS m (p + 128) [C8 (Z_to_bv 64 ma)] ->
    mem_inv psegsAS m -> stk psegsAS m lo (bv_unsigned sp) -> lo + 80 <= bv_unsigned sp -> ATOP <= lo ->
    rng RNG lo (bv_unsigned sp - lo) -> rng RNG AddrAS.img_lo (AddrAS.img_hi - AddrAS.img_lo) ->
    shbase_ok psegsAS m -> gz_blkA m p -> gz_fpA RNG p ->
    (p + 248 <= bv_unsigned sp - 80 \/ bv_unsigned sp <= p) ->
    (forall (a0' a1' a2' a3' a4' : word) (m' : mem),
       munch [(bv_unsigned sp - 80, bv_unsigned sp); (p + 120, p + 124); (p + 128, p + 136)] m m' ->
       wmono psegsAS m m' -> mem_inv psegsAS m' -> stk psegsAS m' lo (bv_unsigned sp) ->
       rw_cells psegsAS m' (p + 120) [C4 (Z_to_bv 64 0)] -> rw_cells psegsAS m' (p + 128) [C8 (Z_to_bv 64 0)] ->
       evtF psegsAS RNG Q
         (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0' a1' a2' a3' a4' a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom psegsAS))) ->
    evtF psegsAS RNG Q
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 p) (Z_to_bv 64 0) (Z_to_bv 64 0) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6
               s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 AddrAS.f_gz_error) fc None m (seg_rom psegsAS)).
  Proof.
    intros until ma. intros Hp Hp2 M0 Hma C120 C128 MI ST LO LOA FSTK FIMG (GOT & SHV) (AL & SZ & RV) (FP & FPS) SEP K.
    pose proof (@ATOP_lo rc) as ALO. pose proof ST as (LO0 & SPH & _).
    pose proof (munch_refl [(bv_unsigned sp - 80, bv_unsigned sp); (p + 120, p + 124); (p + 128, p + 136)] m) as MU.
    pose proof (wmono_refl psegsAS m) as WM.
    unfold A_SHGOT, A_SHVAR in GOT, SHV.
    pose proof (nshz_248 p ltac:(lia) AL) as N31.
    unfold shz0 in SZ. rewrite N31 in SZ. unfold shadow_of in SZ.
    rewrite N31 in FPS. unfold shadow_of in FPS. change (Z.of_nat 31) with 31 in FPS.
    assert (HN31 : Z.of_nat (length (repeat (Z_to_bv 8 0) 31)) = 31) by (rewrite repeat_length; reflexivity).
    assert (SV1 : Z.shiftr p 3 + SHB + 31 <= bv_unsigned sp - 80).
    { unfold amem_rng, SHB, HIGHMEM_LO in *. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      Z.div_mod_to_equations. lia. }
    assert (SV0 : 0 <= Z.shiftr p 3 + SHB) by (unfold SHB; rewrite Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia).
    assert (SVP : Z.shiftr p 3 + SHB + 31 <= p \/ p + 248 <= Z.shiftr p 3 + SHB).
    { unfold amem_rng, SHB, HIGHMEM_LO in *. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      Z.div_mod_to_equations. lia. }
    set (SV := Z.shiftr p 3 + SHB) in *. assert (ESV : id (SV = Z.shiftr p 3 + SHB)) by reflexivity. clearbody SV.
    zstep. carve_frame 80%nat ST. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    zstep. zstep. zstep. zstep.
    zstep. zstep. zstep. vsh p 128 SV ESV. shz_rd SZ 16. zstep. zstep. if_false.

    zstep. zstep. zstep. brF_f B0. clear B0.

    zstep. zstep. vsh p 120 SV ESV. shz_rd SZ 15. zstep. zstep. if_false.

    zstep. zstep. zstep. if_true.

    zstep. zstep. if_false. zstep.

    zstep. zstep. vsh p 120 SV ESV. shz_rd SZ 15. zstep. zstep. if_false. zstep. zstep.
    zstep. if_false. zstep. if_true.
    zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. release_frame FR ST (bv_unsigned sp). zstep. zstep.
    eapply K; [exact MU | exact WM | exact MI | exact ST | assumption | assumption].
  Qed.




  Lemma gze_free_headA : forall (RNG : footprint) (Q : machine_state -> Prop)
      (ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (F : bvmap 5 word) (fc : bv 32) (m : mem) (lo p e ma : Z),
    0 < p -> p + 248 <= 2 ^ 64 -> - 2 ^ 31 <= e < 2 ^ 31 -> e <> -4 -> ma <> 0 -> 0 <= ma < 2 ^ 64 ->
    rw_cells psegsAS m (p + 120) [C4 (Z_to_bv 64 e)] -> rw_cells psegsAS m (p + 128) [C8 (Z_to_bv 64 ma)] ->
    mem_inv psegsAS m -> stk psegsAS m lo (bv_unsigned sp) -> lo + 80 <= bv_unsigned sp -> ATOP <= lo ->
    rng RNG lo (bv_unsigned sp - lo) -> rng RNG AddrAS.img_lo (AddrAS.img_hi - AddrAS.img_lo) ->
    shbase_ok psegsAS m -> gz_blkA m p -> gz_fpA RNG p ->
    (p + 248 <= bv_unsigned sp - 80 \/ bv_unsigned sp <= p) ->
    (forall (m1 : mem) (j8 : list byte),
       munch [(bv_unsigned sp - 80, bv_unsigned sp)] m m1 -> wmono psegsAS m m1 -> mem_inv psegsAS m1 ->
       stk psegsAS m1 lo (bv_unsigned sp - 80) ->
       rw_cells psegsAS m1 (bv_unsigned sp + -80)
         [CB 8 j8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] ->
       rw_cells psegsAS m1 (p + 120) [C4 (Z_to_bv 64 e)] -> rw_cells psegsAS m1 (p + 128) [C8 (Z_to_bv 64 ma)] ->
       evtF psegsAS RNG Q
         (MS (mkR (Z_to_bv 64 (AddrAS.f_gz_error + 132)) (Z_to_bv 64 (bv_unsigned sp + -80)) gp tp t0 t1 t2
                  (Z_to_bv 64 0) (Z_to_bv 64 (p + 120)) (Z_to_bv 64 ma) (Z_to_bv 64 0) (Z_to_bv 64 ma)
                  (Z_to_bv 64 e) (Z_to_bv 64 (-4)) a5 a6 a7 (Z_to_bv 64 (p + 128)) (Z_to_bv 64 p) (Z_to_bv 64 SHB)
                  (Z_to_bv 64 (Z.shiftr p 3 + SHB + 16)) (Z_to_bv 64 0) s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (Z_to_bv 64 AddrAS.f___interceptor_trampoline_free) fc None m1 (seg_rom psegsAS))) ->
    evtF psegsAS RNG Q
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 p) (Z_to_bv 64 0) (Z_to_bv 64 0) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6
               s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 AddrAS.f_gz_error) fc None m (seg_rom psegsAS)).
  Proof.
    intros until ma. intros Hp Hp2 Her Herr M0 Hma C120 C128 MI ST LO LOA FSTK FIMG (GOT & SHV) (AL & SZ & RV) (FP & FPS)
      SEP K.
    pose proof (@ATOP_lo rc) as ALO. pose proof ST as (LO0 & SPH & _).
    pose proof (munch_refl [(bv_unsigned sp - 80, bv_unsigned sp)] m) as MU.
    pose proof (wmono_refl psegsAS m) as WM.
    unfold A_SHGOT, A_SHVAR in GOT, SHV.
    pose proof (nshz_248 p ltac:(lia) AL) as N31.
    unfold shz0 in SZ. rewrite N31 in SZ. unfold shadow_of in SZ.
    rewrite N31 in FPS. unfold shadow_of in FPS. change (Z.of_nat 31) with 31 in FPS.
    assert (HN31 : Z.of_nat (length (repeat (Z_to_bv 8 0) 31)) = 31) by (rewrite repeat_length; reflexivity).
    assert (SV1 : Z.shiftr p 3 + SHB + 31 <= bv_unsigned sp - 80).
    { unfold amem_rng, SHB, HIGHMEM_LO in *. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      Z.div_mod_to_equations. lia. }
    assert (SV0 : 0 <= Z.shiftr p 3 + SHB) by (unfold SHB; rewrite Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia).
    assert (SVP : Z.shiftr p 3 + SHB + 31 <= p \/ p + 248 <= Z.shiftr p 3 + SHB).
    { unfold amem_rng, SHB, HIGHMEM_LO in *. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      Z.div_mod_to_equations. lia. }
    set (SV := Z.shiftr p 3 + SHB) in *. assert (ESV : id (SV = Z.shiftr p 3 + SHB)) by reflexivity. clearbody SV.
    zstep. carve_frame 80%nat ST. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    zstep. zstep. zstep. zstep.
    zstep. zstep. zstep. vsh p 128 SV ESV. shz_rd SZ 16. zstep. zstep. if_false.
    zstep. zstep. zstep. brF_f B0. clear B0.
    zstep. zstep. vsh p 120 SV ESV. shz_rd SZ 15. zstep. zstep. if_false.

    zstep. rewrite (sx32_small e) by lia || idtac. zstep. zstep. brF_f B0. clear B0.

    zstep. zstep. zstep. zstep.
    unfold id in ESV. subst SV.
    replace (bv_unsigned sp + -80) with (bv_unsigned sp - 80) in ST by lia.
    eapply K; [exact MU | exact WM | exact MI | exact ST | exact FR | assumption | assumption].
  Qed.






  Lemma gze_free_tailA : forall (RNG : footprint) (Q : machine_state -> Prop)
      (sp gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (ra0 s00 sv1 s20 s30 s40 s50 s60 s70 : word) (j8 : list byte)
      (F : bvmap 5 word) (fc : bv 32) (m : mem) (lo p v120 v128 : Z),
    0 < p -> p + 248 <= 2 ^ 64 ->
    rw_cells psegsAS m (p + 120) [C4 (Z_to_bv 64 v120)] -> rw_cells psegsAS m (p + 128) [C8 (Z_to_bv 64 v128)] ->
    mem_inv psegsAS m -> stk psegsAS m lo (bv_unsigned sp - 80) ->
    rw_cells psegsAS m (bv_unsigned sp + -80)
      [CB 8 j8; C8 s70; C8 s60; C8 s50; C8 s40; C8 s30; C8 s20; C8 sv1; C8 s00; C8 ra0] ->
    lo + 80 <= bv_unsigned sp -> ATOP <= lo -> bv_unsigned sp <= 2 ^ 47 ->
    rng RNG lo (bv_unsigned sp - lo) -> rng RNG AddrAS.img_lo (AddrAS.img_hi - AddrAS.img_lo) ->
    gz_blkA m p -> gz_fpA RNG p ->
    (p + 248 <= bv_unsigned sp - 80 \/ bv_unsigned sp <= p) ->
    (forall (a0' a1' a2' a3' a4' : word) (m' : mem),
       munch [(p + 120, p + 124); (p + 128, p + 136)] m m' -> wmono psegsAS m m' -> mem_inv psegsAS m' ->
       stk psegsAS m' lo (bv_unsigned sp) ->
       rw_cells psegsAS m' (p + 120) [C4 (Z_to_bv 64 0)] -> rw_cells psegsAS m' (p + 128) [C8 (Z_to_bv 64 0)] ->
       evtF psegsAS RNG Q
         (MS (mkR ra0 sp gp tp t0 t1 t2 s00 sv1 a0' a1' a2' a3' a4' a5 a6 a7 s20 s30 s40 s50 s60 s70 s8 s9 s10 s11
                  t3 t4 t5 t6)
             F (ret_pc ra0) fc None m' (seg_rom psegsAS))) ->
    evtF psegsAS RNG Q
      (MS (mkR (Z_to_bv 64 (AddrAS.f_gz_error + 132)) (Z_to_bv 64 (bv_unsigned sp + -80)) gp tp t0 t1 t2
               (Z_to_bv 64 0) (Z_to_bv 64 (p + 120)) a0 a1 a2 a3 a4 a5 a6 a7 (Z_to_bv 64 (p + 128)) (Z_to_bv 64 p)
               (Z_to_bv 64 SHB) (Z_to_bv 64 (Z.shiftr p 3 + SHB + 16)) (Z_to_bv 64 0) s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 (AddrAS.f_gz_error + 132)) fc None m (seg_rom psegsAS)).
  Proof.
    intros until v128. intros Hp Hp2 C120 C128 MI ST FR LO LOA SPHI FSTK FIMG (AL & SZ & RV) (FP & FPS) SEP K.
    pose proof (@ATOP_lo rc) as ALO.
    assert (USP : bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -80)) = bv_unsigned sp - 80)
      by (rewrite unsigned_lit by lia; lia).
    pose proof (munch_refl [(p + 120, p + 124); (p + 128, p + 136)] m) as MU. pose proof (wmono_refl psegsAS m) as WM.
    pose proof (nshz_248 p ltac:(lia) AL) as N31.
    unfold shz0 in SZ. rewrite N31 in SZ. unfold shadow_of in SZ.
    rewrite N31 in FPS. unfold shadow_of in FPS. change (Z.of_nat 31) with 31 in FPS.
    assert (HN31 : Z.of_nat (length (repeat (Z_to_bv 8 0) 31)) = 31) by (rewrite repeat_length; reflexivity).
    assert (SV1 : Z.shiftr p 3 + SHB + 31 <= bv_unsigned sp - 80).
    { unfold amem_rng, SHB, HIGHMEM_LO in *. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      Z.div_mod_to_equations. lia. }
    assert (SV0 : 0 <= Z.shiftr p 3 + SHB) by (unfold SHB; rewrite Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia).
    assert (SVP : Z.shiftr p 3 + SHB + 31 <= p \/ p + 248 <= Z.shiftr p 3 + SHB).
    { unfold amem_rng, SHB, HIGHMEM_LO in *. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      Z.div_mod_to_equations. lia. }
    set (SV := Z.shiftr p 3 + SHB) in *. assert (ESV : id (SV = Z.shiftr p 3 + SHB)) by reflexivity. clearbody SV.
    replace (bv_unsigned sp - 80) with (bv_unsigned sp + -80) in ST by lia.

    zstep. zstep.

    shz_rd SZ 16. zstep. zstep. if_false. zstep.

    zstep. zstep. vsh p 120 SV ESV. shz_rd SZ 15. zstep. zstep. if_false. zstep. zstep.

    zstep. if_false. zstep. if_true.

    zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. release_frame FR ST (bv_unsigned sp). zstep. zstep.
    eapply K; [exact MU | exact WM | exact MI | exact ST | assumption | assumption].
  Qed.
End GzErrNullWalkA.






Lemma gze_route_splitA : forall (m : mem) (Lm : N -> option ablk3) (g : gzst) (ma : Z),
  GzStateA.msg_okA m Lm g ma ->
  (ma = 0 /\ gz_msg_freed g = None /\ GzCloseCalleeSA.msg_freesA g = [])
  \/ (exists b s k, gz_msg g = GzMsg b s /\ gz_err g <> Z_MEM_ERROR /\ gz_msg_freed g = Some b
                    /\ GzCloseCalleeSA.msg_freesA g = [b] /\ Lm b = Some k /\ LibBlkMapA.ab3_addr k = ma).
Proof.
  intros m Lm g ma H. unfold GzStateA.msg_okA in H. unfold GzCloseCalleeSA.msg_freesA, gz_msg_freed.
  destruct (gz_msg g) as [|b s] eqn:EM.
  - left. split; [exact H|]. split; reflexivity.
  - right. destruct H as (HE & (k & Lk & Ak & _) & _).
    exists b, s, k. destruct (Z.eqb_spec (gz_err g) Z_MEM_ERROR) as [E|E]; [contradiction|].
    split; [reflexivity|]. split; [exact E|]. split; [reflexivity|]. split; [reflexivity|].
    split; [exact Lk | exact Ak].
Qed.

Section GzErrNullAtA.
  Context {rc : runConstT}.

  Variable AHEAPS : alayout -> footprint -> astateA -> list ablock -> mem -> Prop.
  Variable apresS : list ablock -> Z -> (Z -> Prop) -> mem -> mem -> Prop.
  Variable sched_rep : mem -> DSA -> Prop.
  Variable sched_fp : Z -> Prop.
  Variable rauxv_okA : mem -> Z -> Prop.
  Variable sys_preA : Z -> mem -> SysState.sysS -> word -> word -> Z -> Prop.
  Variable errno_preA : Z -> mem -> word -> word -> word -> Prop.
  Variable sys_cellsA : mem -> SysState.sysS -> Prop.
  Variable errno_addrA : word -> Z.
  Variable sys_fpA : Z -> Prop.
  Variable RATPA : Z.
  Variable rt_cellsS : mem -> Prop.
  Variable glob_shzS : mem -> Prop.
  Variable atraces_okS : alayout -> Prop.
  Variable aresv_okS : alayout -> Prop.
  Variable RESV : list (Z * Z).
  Variable gz_infrep : mem -> (N -> option ablk3) -> Z -> ZIface.zstrm -> InflateState.inflate_state -> Prop.
  Variables (FREE_DEPTH_SA IEND_DEPTH_SA GZERRN_DEPTH_SA : Z).

  #[local] Abbreviation call_preA :=
    (@GzCallA.gz_call_preA rc psegsAS AddrAS.img_lo AddrAS.img_hi AHEAPS sched_rep rauxv_okA
       sys_preA errno_preA errno_addrA RATPA rt_cellsS glob_shzS atraces_okS aresv_okS).
  #[local] Abbreviation call_postA :=
    (@GzCallA.gz_call_postA rc psegsAS AHEAPS apresS sched_rep sched_fp rauxv_okA sys_cellsA
       errno_addrA sys_fpA rt_cellsS glob_shzS).
  #[local] Abbreviation cpreE :=
    (@GzCloseCalleeSA.cpreA rc AHEAPS sched_rep rauxv_okA sys_preA errno_preA errno_addrA RATPA rt_cellsS glob_shzS
       atraces_okS aresv_okS).
  #[local] Abbreviation cpostE :=
    (@GzCloseCalleeSA.callee_postA rc AHEAPS apresS sched_rep sched_fp rauxv_okA sys_cellsA errno_addrA sys_fpA
       rt_cellsS glob_shzS).
  #[local] Abbreviation xsysA := (GzCallA.gz_xsysA sched_fp errno_addrA sys_fpA).
  #[local] Abbreviation bmapA := LibBlkMapA.bmapA.


  Hypothesis HPF : @GzCallA.GZA_PRE_FRAME rc psegsAS AddrAS.img_lo AddrAS.img_hi AHEAPS sched_rep rauxv_okA
                     sys_preA errno_preA errno_addrA RATPA rt_cellsS glob_shzS atraces_okS aresv_okS.
  Hypothesis L1 : GzCallA.GZA_SYS_PRE psegsAS sys_preA sys_cellsA.
  Hypothesis L2 : GzCallA.GZA_ERRNO_CELL psegsAS errno_preA errno_addrA.
  Hypothesis L3 : @GzCallA.GZA_AHEAP_BELOW rc AHEAPS.
  Hypothesis L4 : GzCallA.GZA_AHEAP_FP AHEAPS.
  Hypothesis L6 : GzCallA.GZA_RT_SHBASE psegsAS rt_cellsS.

  Hypothesis W_AHEAP : @GzCallA.GZA_AHEAP_WR rc psegsAS AHEAPS.
  Hypothesis W_RAUXV : @GzCallA.GZA_RAUXV_WR rc psegsAS AHEAPS rauxv_okA.
  Hypothesis W_SCHED : @GzCallA.GZA_SCHED_WR rc psegsAS AHEAPS sched_rep.
  Hypothesis W_SYS : @GzCallA.GZA_SYS_WR rc psegsAS AHEAPS sys_cellsA.
  Hypothesis W_ERRNO : @GzCallA.GZA_ERRNO_WR rc psegsAS AHEAPS errno_addrA RATPA.
  Hypothesis W_RT : @GzCallA.GZA_RT_WR rc psegsAS AHEAPS rt_cellsS.
  Hypothesis W_GLOB : @GzCallA.GZA_GLOB_WR rc psegsAS AHEAPS glob_shzS.
  Hypothesis W_STKSH : @GzCallA.GZA_STKSH_WR rc psegsAS AHEAPS.
  Hypothesis W_APRES : @GzCallA.GZA_APRES_WR rc psegsAS apresS.
  Hypothesis A_TRANS : GzCallA.GZA_APRES_TRANS apresS.
  Hypothesis A_MONO : GzCallA.GZA_APRES_MONO apresS.

  Hypothesis H_ROWE : forall L : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.alayout, atraces_okS L ->
    In [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AFREE_PC; AddrAS.f_gz_error + 132] (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.al_U L).

  Hypothesis HFREE : @GzCloseCalleeSA.free_spec_zSA_stmt rc AHEAPS apresS sched_rep sched_fp rauxv_okA sys_preA
    errno_preA sys_cellsA errno_addrA sys_fpA RATPA rt_cellsS glob_shzS atraces_okS aresv_okS RESV FREE_DEPTH_SA.

  Hypothesis HDEPTH : 80 + FREE_DEPTH_SA <= GZERRN_DEPTH_SA.


  Variable aclientS : list ablock -> Z -> Z -> Prop.
  Hypothesis P_SYS : GzCallA.GZA_SYS_PUSH psegsAS sys_preA.
  Hypothesis P_ERRNO : GzCallA.GZA_ERRNO_PUSH errno_preA.
  Hypothesis C_APRES : GzCallA.GZA_APRES_CLIENT psegsAS apresS aclientS.
  Hypothesis C_ABOVE : GzCallA.GZA_ACLIENT_ABOVE aclientS.
  Hypothesis X_BELOW : GzCallA.GZA_XSYS_BELOW sched_fp errno_addrA sys_fpA RATPA.
  Hypothesis C_HEAP : GzCallA.GZA_ACLIENT_HEAP aclientS.
  Hypothesis X_OFFH : GzCallA.GZA_AHEAP_OFF_XSYS AHEAPS sched_fp errno_addrA sys_fpA RATPA.
  Hypothesis C_STKSH : GzCallA.GZA_ACLIENT_STKSH aclientS.
  Hypothesis X_STKSH : GzCallA.GZA_XSYS_OFF_STKSH sched_fp errno_addrA sys_fpA RATPA.
  Hypothesis A_OFFSH : GzCallA.GZA_AHEAP_OFF_SHADOW AHEAPS.

  Hypothesis H_BLKSH : forall (L L' : alayout) (RNG RNG' : footprint) (s s' : astateA) (LBs LBs' : list ablock)
      (m m' : mem) (k : ablk3) (x : Z),
    AHEAPS L RNG s LBs m -> AHEAPS L' RNG' s' LBs' m' ->
    In (GzCallA.to_ablockS k) LBs -> In (GzCallA.to_ablockS k) LBs' ->
    LibBlkMapA.ab3_addr k <= x < LibBlkMapA.ab3_addr k + LibBlkMapA.ab3_size k ->
    m' (Mem.wa (shadow_of x)) = m (Mem.wa (shadow_of x)).

  Hypothesis HFDEPTH : 0 < FREE_DEPTH_SA.

  Hypothesis A_POS : GzCallA.GZA_AHEAP_POS AHEAPS.
  Variable Tg : Z.
  Hypothesis HTG : 0 <= Tg.


  Lemma gzerr_free_siteA : forall (L : alayout) (s0 sp : word),
    atraces_okS L -> bv_unsigned s0 = 0 ->
    bv_unsigned s0 <= bv_unsigned sp
    /\ In [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AFREE_PC; bv_unsigned (Z_to_bv 64 (AddrAS.f_gz_error + 132))] (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.al_U L)
    /\ 4096 <= bv_unsigned (Z_to_bv 64 (AddrAS.f_gz_error + 132))
    /\ bv_unsigned (Z_to_bv 64 (AddrAS.f_gz_error + 132)) <> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AFREE_PC.
  Proof.
    intros L s0 sp HT HS0.
    pose proof (bv_unsigned_in_range _ sp) as SPR. unfold bv_modulus in SPR.
    assert (URA : bv_unsigned (Z_to_bv 64 (AddrAS.f_gz_error + 132)) = AddrAS.f_gz_error + 132)
      by (apply unsigned_lit; lia).
    rewrite URA.
    split; [lia|]. split; [exact (H_ROWE L HT)|]. split; [lia|].
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AFREE_PC. vm_compute. discriminate.
  Qed.




  Lemma gze_entryA : forall L RNG m st d LB LBL FK ra sp tp fc lo B p kS,
    call_preA GZERRN_DEPTH_SA Tg L RNG m st d LB LBL FK ra sp tp fc lo B ->
    In kS LBL -> LibBlkMapA.ab3_addr kS = p -> 248 <= LibBlkMapA.ab3_size kS ->
    mem_inv psegsAS m /\ stk psegsAS m lo (bv_unsigned sp)
    /\ lo + 80 <= bv_unsigned sp /\ ATOP <= lo /\ lo <= bv_unsigned sp - GZERRN_DEPTH_SA
    /\ rng RNG lo (bv_unsigned sp - lo) /\ rng RNG AddrAS.img_lo (AddrAS.img_hi - AddrAS.img_lo)
    /\ shbase_ok psegsAS m /\ gz_fpA RNG p
    /\ (p + 248 <= bv_unsigned sp - 80 \/ bv_unsigned sp <= p)
    /\ (0 <= p /\ p + 248 <= ATOP)
    /\ (forall k, In k (LB ++ LBL) ->
          0 <= LibBlkMapA.ab3_addr k /\ 0 <= LibBlkMapA.ab3_size k
          /\ LibBlkMapA.ab3_addr k + LibBlkMapA.ab3_size k <= ATOP).
  Proof.
    intros L RNG m st d LB LBL FK ra sp tp fc lo B p kS Hpre IkS AkS SkS.
    pose proof HFDEPTH as HF0. pose proof HDEPTH as HD0.
    destruct Hpre as [(P1 & P2 & P3 & P4 & P5 & P6 & P7 & P8 & P9 & P10 & P11 & P12 & P13 & P14 & P15 & P16)
                      (X1 & X2 & X3 & X4 & X5 & X6 & X7 & X8 & X9 & X10 & X11 & X12 & X13 & X14)].
    destruct (L1 _ _ _ _ _ _ P6) as (SC & ST & LD).
    destruct P15 as (F1 & F2 & F3 & F4).
    unfold GzCallA.GZA_PAGE in P9.
    assert (HB : forall k, In k (LB ++ LBL) ->
              0 <= LibBlkMapA.ab3_addr k /\ 0 <= LibBlkMapA.ab3_size k
              /\ LibBlkMapA.ab3_addr k + LibBlkMapA.ab3_size k <= ATOP).
    { intros k Hin.
      assert (INB : In (GzCallA.to_ablockS k) (GzCallA.gz_blocksA LB LBL FK))
        by (unfold GzCallA.gz_blocksA; apply in_or_app; left; apply in_map; exact Hin).
      exact (L3 _ _ _ _ _ _ P1 INB). }
    assert (Hin : In kS (LB ++ LBL)) by (apply in_or_app; right; exact IkS).
    assert (INB : In (GzCallA.to_ablockS kS) (GzCallA.gz_blocksA LB LBL FK))
      by (unfold GzCallA.gz_blocksA; apply in_or_app; left; apply in_map; exact Hin).
    destruct (HB kS Hin) as (B0 & BS0 & B1).
    destruct (L4 _ _ _ _ _ kS P1 INB) as (R1 & R2).
    rewrite AkS in R1, R2, B0, B1.
    assert (NL : Z.of_nat (nshz p 248) <= Z.of_nat (nshz p (LibBlkMapA.ab3_size kS))).
    { unfold nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia. }
    apply (fun H => ExecF.rng_sub RNG p (LibBlkMapA.ab3_size kS) p 248 H (Z.le_refl p) ltac:(lia)) in R1.
    apply (fun H => ExecF.rng_sub RNG (shadow_of p) (Z.of_nat (nshz p (LibBlkMapA.ab3_size kS))) (shadow_of p)
                      (Z.of_nat (nshz p 248)) H (Z.le_refl _) ltac:(lia)) in R2.
    split; [exact P10|]. split; [exact ST|]. split; [lia|]. split; [lia|]. split; [exact LD|].
    split; [apply (ExecF.rng_sub RNG lo (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.al_top L - lo)); [exact F1 | lia | lia]|].
    split; [exact F3|]. split; [exact (L6 m P11)|]. split; [exact (conj R1 R2)|].
    split; [left; lia|]. split; [lia | exact HB].
  Qed.




  Lemma gze_post_idleA : forall L RNG m m' st d LB LBL FK ra sp tp fc lo B (X : Z -> Prop) W,
    call_preA GZERRN_DEPTH_SA Tg L RNG m st d LB LBL FK ra sp tp fc lo B ->
    munch W m m' -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.wmono psegsAS m m' ->
    GzCallA.gz_wr_okA (GzCallA.gz_blocksA LB LBL FK) lo (bv_unsigned sp) W ->
    Forall (fun iv => (lo <= fst iv /\ snd iv <= bv_unsigned sp) \/ (forall a, fst iv <= a < snd iv -> X a)) W ->
    mem_inv psegsAS m' -> stk psegsAS m' lo (bv_unsigned sp) ->
    call_postA GZERRN_DEPTH_SA sp tp L RNG LB LBL FK X lo m st d m' LBL fc B RNG.
  Proof.
    intros L RNG m m' st d LB LBL FK ra sp tp fc lo B X W Hpre MU WM WOK WX MI' ST'.
    destruct Hpre as [(P1 & P2 & P3 & P4 & P5 & P6 & P7 & P8 & P9 & P10 & P11 & P12 & P13 & P14 & P15 & P16)
                      (X1 & X2 & X3 & X4 & X5 & X6 & X7 & X8 & X9 & X10 & X11 & X12 & X13 & X14)].
    destruct (L1 _ _ _ _ _ _ P6) as (SC & _ & LD).
    assert (S47 : bv_unsigned sp <= 2 ^ 47) by lia.
    assert (LA : ATOP <= lo) by (unfold GzCallA.GZA_PAGE in P9; lia).
    destruct (W_STKSH L RNG _ _ m m' lo (bv_unsigned sp) W GZERRN_DEPTH_SA P13 P14 P1 P9 S47 LD MU WM WOK)
      as (K1 & K2).
    unfold GzCallA.gz_call_postA, GzCallA.gz_xpostA, GzCallA.gz_dpostA.
    split; [| split; [exact X4 | split; [exact P3 | exact X11]]].
    split; [apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFpZone.fpk_refl|].
    split; [exact MI'|]. split; [exact ST'|].
    split; [exact (W_RAUXV L RNG _ _ m m' lo (bv_unsigned sp) W B P4 P1 P9 S47 P5 MU WM WOK)|].
    split; [exact (W_AHEAP L RNG _ _ m m' lo (bv_unsigned sp) W P1 P9 S47 MU WM WOK)|].
    split; [exact P2|].
    split.
    { apply (W_APRES _ lo (bv_unsigned sp) _ W m m' LA);
        [intros b Hb; exact (proj2 (proj2 (L3 _ _ _ _ _ _ P1 Hb))) | exact MU | exact WM |].
      eapply Forall_impl; [| exact WX].
      intros iv [H|H]; [left; exact H | right; intros a Ha; left; exact (H a Ha)]. }
    split; [exact (W_SYS L RNG _ _ m m' lo (bv_unsigned sp) W _ SC P1 P9 S47 MU WM WOK)|].
    split; [exact (W_ERRNO L RNG _ _ m m' lo (bv_unsigned sp) W tp _ (L2 _ _ _ _ _ P7) P1 P9 S47 X1 MU WM WOK)|].
    split; [exact (W_SCHED L RNG _ _ m m' lo (bv_unsigned sp) W d P8 P1 P9 S47 MU WM WOK)|].
    split; [exact (fun k Hk => or_introl Hk)|].
    split; [exact (W_RT L RNG _ _ m m' lo (bv_unsigned sp) W P11 P1 P9 S47 MU WM WOK)|].
    split; [exact (W_GLOB L RNG _ _ m m' lo (bv_unsigned sp) W P12 P1 P9 S47 MU WM WOK)|].
    split; [exact K1 | exact K2].
  Qed.





  Lemma gze_free_midA : forall (L : alayout) (RNG RNG' : footprint) (m m1 m2 : mem) (st st' : PStateA) (d d' : DSA)
      (LB LBL LBL' : list ablk3) (FK : list ablock) (ra sp tp : word) (fc fc' : bv 32) (lo B p : Z) (kS km : ablk3)
      (b : N) (e ma : Z) (FRc : list cell),
    call_preA GZERRN_DEPTH_SA Tg L RNG m st d LB LBL FK ra sp tp fc lo B ->
    In kS LBL -> LibBlkMapA.ab3_addr kS = p -> 248 <= LibBlkMapA.ab3_size kS -> gz_blkA m p ->
    bmapA (DState.d_blocks d) LBL b = Some km ->
    (LibBlkMapA.ab3_addr km + LibBlkMapA.ab3_size km <= p \/ p + 248 <= LibBlkMapA.ab3_addr km) ->
    munch [(bv_unsigned sp - 80, bv_unsigned sp)] m m1 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.wmono psegsAS m m1 ->
    rw_cells psegsAS m1 (bv_unsigned sp + -80) FRc -> Z.of_nat (cells_size FRc) = 80 ->
    rw_cells psegsAS m1 (p + 120) [C4 (Z_to_bv 64 e)] -> rw_cells psegsAS m1 (p + 128) [C8 (Z_to_bv 64 ma)] ->
    call_postA FREE_DEPTH_SA (Z_to_bv 64 (bv_unsigned sp + -80)) tp L RNG LB LBL FK
      (GzStateBlkA.gz_blks_fpA (bmapA (DState.d_blocks d) LBL) [b]) lo m1 st' d' m2 LBL' fc' B RNG' ->
    In kS LBL' /\ rw_cells psegsAS m2 (bv_unsigned sp + -80) FRc
    /\ rw_cells psegsAS m2 (p + 120) [C4 (Z_to_bv 64 e)] /\ rw_cells psegsAS m2 (p + 128) [C8 (Z_to_bv 64 ma)]
    /\ gz_blkA m2 p /\ gz_fpA RNG' p
    /\ rng RNG' lo (bv_unsigned sp - lo) /\ rng RNG' AddrAS.img_lo (AddrAS.img_hi - AddrAS.img_lo)
    /\ mem_inv psegsAS m2 /\ stk psegsAS m2 lo (bv_unsigned sp - 80).
  Proof.
    intros L RNG RNG' m m1 m2 st st' d d' LB LBL LBL' FK ra sp tp fc fc' lo B p kS km b e ma FRc
      Hpre IkS AkS SkS BLK Lkm APk MU1 WM1 FR1 SZF C120 C128 Hpost.
    destruct (gze_entryA L RNG m st d LB LBL FK ra sp tp fc lo B p kS Hpre IkS AkS SkS)
      as (MI & ST & LO80 & LOA & LD & FSTK & FIMG & SB & FPA & SEP & (HP0 & HPB) & HB).
    pose proof (@ATOP_hi rc) as AHI. pose proof (@ATOP_lo rc) as ALO.
    destruct Hpre as [(P1 & P2 & P3 & P4 & P5 & P6 & P7 & P8 & P9 & P10 & P11 & P12 & P13 & P14 & P15 & P16)
                      (X1 & X2 & X3 & X4 & X5 & X6 & X7 & X8 & X9 & X10 & X11 & X12 & X13 & X14)].
    assert (S47 : bv_unsigned sp <= 2 ^ 47) by lia.
    pose proof (bv_unsigned_in_range _ sp) as SPR. unfold bv_modulus in SPR.
    assert (USP : bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -80)) = bv_unsigned sp - 80)
      by (rewrite unsigned_lit by lia; lia).
    destruct Hpost as ((FPK & MI2 & STK2 & RX2 & AH2 & LR2 & AP2 & SC2 & EC2 & SR2 & KP2 & RT2 & GL2 & SZ2 & SW2)
                       & XP & ND & IDS).
    rewrite USP in STK2, AP2.

    assert (WOK1 : GzCallA.gz_wr_okA (GzCallA.gz_blocksA LB LBL FK) lo (bv_unsigned sp)
                     [(bv_unsigned sp - 80, bv_unsigned sp)]).
    { unfold GzCallA.gz_wr_okA. apply Forall_cons; [cbn [fst snd]; left; lia| apply Forall_nil]. }
    pose proof (W_AHEAP L RNG _ _ m m1 lo (bv_unsigned sp) _ P1 P9 S47 MU1 WM1 WOK1) as HA1.

    pose proof (LibBlkMapA.bmapA_In _ _ _ _ Lkm) as INm.
    assert (XK : forall a, GzStateBlkA.gz_blks_fpA (bmapA (DState.d_blocks d) LBL) [b] a ->
                   LibBlkMapA.ab3_addr km <= a < LibBlkMapA.ab3_addr km + LibBlkMapA.ab3_size km).
    { intros a (b0 & k0 & [<-|[]] & Lk0 & Hk0). rewrite Lkm in Lk0. injection Lk0 as <-. exact Hk0. }
    destruct (HB km (in_or_app _ _ _ (or_intror INm))) as (KM0 & KM1 & KM2).

    assert (IkS' : In kS LBL').
    { destruct (KP2 kS IkS) as [H|H]; [exact H|]. exfalso.
      pose proof (XK p (H p ltac:(lia))). lia. }
    assert (INBs : In (GzCallA.to_ablockS kS) (GzCallA.gz_blocksA LB LBL FK))
      by (unfold GzCallA.gz_blocksA; apply in_or_app; left; apply in_map; apply in_or_app; right; exact IkS).
    assert (INBs' : In (GzCallA.to_ablockS kS) (GzCallA.gz_blocksA LB LBL' FK))
      by (unfold GzCallA.gz_blocksA; apply in_or_app; left; apply in_map; apply in_or_app; right; exact IkS').

    assert (KEEP : forall a, 0 <= a < 2 ^ 64 -> aclientS (GzCallA.gz_blocksA LB LBL FK) (bv_unsigned sp - 80) a ->
               ~ GzStateBlkA.gz_blks_fpA (bmapA (DState.d_blocks d) LBL) [b] a -> ~ xsysA tp a ->
               m2 (Mem.wa a) = m1 (Mem.wa a)
               /\ (wview psegsAS m1 (Mem.wa a) <> None -> wview psegsAS m2 (Mem.wa a) <> None)).
    { intros a Ha HC HX HS. apply (C_APRES _ _ _ m1 m2 a AP2 Ha HC). intros [H|H]; [exact (HX H) | exact (HS H)]. }

    assert (FRK : forall a, bv_unsigned sp - 80 <= a < bv_unsigned sp ->
               m2 (Mem.wa a) = m1 (Mem.wa a)
               /\ (wview psegsAS m1 (Mem.wa a) <> None -> wview psegsAS m2 (Mem.wa a) <> None)).
    { intros a Ha. apply KEEP; [lia | apply C_ABOVE; lia | intros H; pose proof (XK a H); lia |].
      intros H. rewrite X1 in H. pose proof (X_BELOW a H). lia. }

    assert (HDK : forall a, p <= a < p + 248 ->
               m2 (Mem.wa a) = m1 (Mem.wa a)
               /\ (wview psegsAS m1 (Mem.wa a) <> None -> wview psegsAS m2 (Mem.wa a) <> None)).
    { intros a Ha. apply KEEP; [lia | | intros H; pose proof (XK a H); lia |].
      - apply (C_HEAP _ _ a kS INBs). lia.
      - intros H. rewrite X1 in H. apply (X_OFFH L RNG _ _ m1 (GzCallA.to_ablockS kS) a HA1 INBs); [| exact H].
        cbn [GzCallA.to_ablockS OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ab_size].
        unfold LibBlkMapA.ab3_addr, LibBlkMapA.ab3_size in AkS, SkS. lia. }
    split; [exact IkS'|].
    split.
    { apply (GzStateKeepA.rw_cells_agree_wkA m1 m2 _ FRc FR1).
      - intros a Ha Hw. cbv beta in Ha. rewrite SZF in Ha. exact (proj2 (FRK a ltac:(lia)) Hw).
      - intros a Ha. cbv beta in Ha. rewrite SZF in Ha. exact (proj1 (FRK a ltac:(lia))). }
    split.
    { apply (GzStateKeepA.rw_cells_agree_wkA m1 m2 _ _ C120).
      - intros a Ha Hw. cbv beta in Ha. cbn [cells_size csize] in Ha. exact (proj2 (HDK a ltac:(lia)) Hw).
      - intros a Ha. cbv beta in Ha. cbn [cells_size csize] in Ha. exact (proj1 (HDK a ltac:(lia))). }
    split.
    { apply (GzStateKeepA.rw_cells_agree_wkA m1 m2 _ _ C128).
      - intros a Ha Hw. cbv beta in Ha. cbn [cells_size csize] in Ha. exact (proj2 (HDK a ltac:(lia)) Hw).
      - intros a Ha. cbv beta in Ha. cbn [cells_size csize] in Ha. exact (proj1 (HDK a ltac:(lia))). }

    destruct BLK as (AL & SZ & RV).
    assert (SHL : forall x, 0 <= x < ATOP -> 0 <= shadow_of x /\ shadow_of x < bv_unsigned sp - 80).
    { intros x Hx. unfold shadow_of, SHB. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      Z.div_mod_to_equations. lia. }
    assert (SHK : forall x, p <= x < p + 248 -> m2 (Mem.wa (shadow_of x)) = m (Mem.wa (shadow_of x))).
    { intros x Hx.
      rewrite (H_BLKSH L L RNG RNG' _ _ _ _ m1 m2 kS x HA1 AH2 INBs INBs' ltac:(lia)).
      destruct (SHL x ltac:(lia)) as (SH0 & SH1).
      apply MU1. rewrite wa_unsigned by lia. cbn [outside]. split; [lia | exact I]. }
    split.
    { split; [exact AL|]. split; [| exact RV].
      exact (GzStateA.shz0_agreeA psegsAS m m2 p 248 HP0 ltac:(lia) SZ SHK). }
    split.
    { destruct (L4 _ _ _ _ _ kS AH2 INBs') as (R1 & R2). rewrite AkS in R1, R2.
      assert (NL : Z.of_nat (nshz p 248) <= Z.of_nat (nshz p (LibBlkMapA.ab3_size kS))).
      { unfold nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia. }
      split.
      - exact (ExecF.rng_sub RNG' p (LibBlkMapA.ab3_size kS) p 248 R1 (Z.le_refl p) ltac:(lia)).
      - exact (ExecF.rng_sub RNG' (shadow_of p) (Z.of_nat (nshz p (LibBlkMapA.ab3_size kS))) (shadow_of p)
                 (Z.of_nat (nshz p 248)) R2 (Z.le_refl _) ltac:(lia)). }
    split; [exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFpZone.rng_fpk L RNG RNG' _ _ FPK FSTK (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFpZone.zapart_atop L _ _ LOA))|].
    split.
    { apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFpZone.rng_fpk L RNG RNG' _ _ FPK FIMG). apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFpZone.zapart_img. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AIMG_HI. lia. }
    split; [exact MI2 | exact STK2].
  Qed.




  Lemma gze_fold_freeA : forall (L : alayout) (RNG RNG' : footprint) (m m1 m2 m' : mem) (st st' : PStateA)
      (d d' : DSA) (LB LBL LBL' : list ablk3) (FK : list ablock) (ra sp tp : word) (fc fc' : bv 32) (lo B p : Z)
      (g : gzst) (b : N) (km kS : ablk3),
    call_preA GZERRN_DEPTH_SA Tg L RNG m st d LB LBL FK ra sp tp fc lo B ->
    In kS LBL' -> LibBlkMapA.ab3_addr kS = p -> 248 <= LibBlkMapA.ab3_size kS ->
    gz_msg_freed g = Some b -> bmapA (DState.d_blocks d) LBL b = Some km ->
    munch [(bv_unsigned sp - 80, bv_unsigned sp)] m m1 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.wmono psegsAS m m1 ->
    call_postA FREE_DEPTH_SA (Z_to_bv 64 (bv_unsigned sp + -80)) tp L RNG LB LBL FK
      (GzStateBlkA.gz_blks_fpA (bmapA (DState.d_blocks d) LBL) [b]) lo m1 st' d' m2 LBL' fc' B RNG' ->
    munch [(p + 120, p + 124); (p + 128, p + 136)] m2 m' -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.wmono psegsAS m2 m' ->
    mem_inv psegsAS m' -> stk psegsAS m' lo (bv_unsigned sp) ->
    call_postA GZERRN_DEPTH_SA sp tp L RNG LB LBL FK (GzOpenSA.gz_error_xA (bmapA (DState.d_blocks d) LBL) p g)
      lo m st' d' m' LBL' fc' B RNG'.
  Proof.
    intros L RNG RNG' m m1 m2 m' st st' d d' LB LBL LBL' FK ra sp tp fc fc' lo B p g b km kS
      Hpre IkS' AkS SkS EF Lkm MU1 WM1 Hpost MU2 WM2 MI' ST'.
    pose proof HFDEPTH as HF0. pose proof HDEPTH as HD0.
    pose proof (@ATOP_hi rc) as AHI. pose proof (@ATOP_lo rc) as ALO.
    destruct Hpre as [(P1 & P2 & P3 & P4 & P5 & P6 & P7 & P8 & P9 & P10 & P11 & P12 & P13 & P14 & P15 & P16)
                      (X1 & X2 & X3 & X4 & X5 & X6 & X7 & X8 & X9 & X10 & X11 & X12 & X13 & X14)].
    destruct (L1 _ _ _ _ _ _ P6) as (SC & _ & LD).
    assert (S47 : bv_unsigned sp <= 2 ^ 47) by lia.
    assert (LA : ATOP <= lo) by (unfold GzCallA.GZA_PAGE in P9; lia).
    pose proof (bv_unsigned_in_range _ sp) as SPR. unfold bv_modulus in SPR.
    assert (USP : bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -80)) = bv_unsigned sp - 80)
      by (rewrite unsigned_lit by lia; lia).
    destruct Hpost as ((FPK & MI2 & STK2 & RX2 & AH2 & LR2 & AP2 & SC2 & EC2 & SR2 & KP2 & RT2 & GL2 & SZ2 & SW2)
                       & XP & ND & IDS).
    rewrite USP in STK2, AP2.
    assert (WOK1 : GzCallA.gz_wr_okA (GzCallA.gz_blocksA LB LBL FK) lo (bv_unsigned sp)
                     [(bv_unsigned sp - 80, bv_unsigned sp)]).
    { unfold GzCallA.gz_wr_okA. apply Forall_cons; [cbn [fst snd]; left; lia| apply Forall_nil]. }
    pose proof (W_AHEAP L RNG _ _ m m1 lo (bv_unsigned sp) _ P1 P9 S47 MU1 WM1 WOK1) as HA1.
    assert (INBs' : In (GzCallA.to_ablockS kS) (GzCallA.gz_blocksA LB LBL' FK))
      by (unfold GzCallA.gz_blocksA; apply in_or_app; left; apply in_map; apply in_or_app; right; exact IkS').
    assert (WOK2 : GzCallA.gz_wr_okA (GzCallA.gz_blocksA LB LBL' FK) lo (bv_unsigned sp)
                     [(p + 120, p + 124); (p + 128, p + 136)]).
    { unfold GzCallA.gz_wr_okA.
      apply Forall_cons; [cbn [fst snd]; right; exists kS; split; [exact INBs' | lia]|].
      apply Forall_cons; [cbn [fst snd]; right; exists kS; split; [exact INBs' | lia]|].
      apply Forall_nil. }
    pose proof (LibBlkMapA.bmapA_In _ _ _ _ Lkm) as INm.
    assert (INBm : In (GzCallA.to_ablockS km) (GzCallA.gz_blocksA LB LBL FK))
      by (unfold GzCallA.gz_blocksA; apply in_or_app; left; apply in_map; apply in_or_app; right; exact INm).
    assert (XIN : forall a, GzStateBlkA.gz_blks_fpA (bmapA (DState.d_blocks d) LBL) [b] a ->
                    GzOpenSA.gz_error_xA (bmapA (DState.d_blocks d) LBL) p g a).
    { intros a Ha. unfold GzOpenSA.gz_error_xA. right; right. exists b. split; [exact EF | exact Ha]. }
    assert (BLW : forall b0, In b0 (GzCallA.gz_blocksA LB LBL FK) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ab_addr b0 + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ab_size b0 <= ATOP)
      by (intros b0 Hb0; exact (proj2 (proj2 (L3 _ _ _ _ _ _ P1 Hb0)))).
    unfold GzCallA.gz_call_postA, GzCallA.gz_xpostA, GzCallA.gz_dpostA.
    split; [| exact (conj XP (conj ND IDS))].
    split; [exact FPK|]. split; [exact MI'|]. split; [exact ST'|].
    split; [exact (W_RAUXV L RNG' _ _ m2 m' lo (bv_unsigned sp) _ B RX2 AH2 P9 S47 P5 MU2 WM2 WOK2)|].
    split; [exact (W_AHEAP L RNG' _ _ m2 m' lo (bv_unsigned sp) _ AH2 P9 S47 MU2 WM2 WOK2)|].
    split; [exact LR2|].
    split.
    { apply (A_TRANS _ _ _ m m1 m').
      - apply (W_APRES _ lo (bv_unsigned sp) _ _ m m1 LA BLW MU1 WM1).
        apply Forall_cons; [cbn [fst snd]; left; lia| apply Forall_nil].
      - apply (A_TRANS _ _ _ m1 m2 m').
        + apply (A_MONO _ (bv_unsigned sp - 80) (bv_unsigned sp) _ _ m1 m2 AP2); [lia|].
          intros a [Ha|Ha]; [left; exact (XIN a Ha) | right; exact Ha].
        + apply (W_APRES _ lo (bv_unsigned sp) _ _ m2 m' LA BLW MU2 WM2).
          unfold GzOpenSA.gz_error_xA.
          apply Forall_cons; [cbn [fst snd]; right; intros a Ha; left; left; lia|].
          apply Forall_cons; [cbn [fst snd]; right; intros a Ha; left; right; left; lia| apply Forall_nil]. }
    split; [exact (W_SYS L RNG' _ _ m2 m' lo (bv_unsigned sp) _ _ SC2 AH2 P9 S47 MU2 WM2 WOK2)|].
    split; [exact (W_ERRNO L RNG' _ _ m2 m' lo (bv_unsigned sp) _ tp _ EC2 AH2 P9 S47 X1 MU2 WM2 WOK2)|].
    split; [exact (W_SCHED L RNG' _ _ m2 m' lo (bv_unsigned sp) _ d' SR2 AH2 P9 S47 MU2 WM2 WOK2)|].
    split; [intros k Hk; destruct (KP2 k Hk) as [H|H]; [left; exact H | right; intros a Ha; exact (XIN a (H a Ha))]|].
    split; [exact (W_RT L RNG' _ _ m2 m' lo (bv_unsigned sp) _ RT2 AH2 P9 S47 MU2 WM2 WOK2)|].
    split; [exact (W_GLOB L RNG' _ _ m2 m' lo (bv_unsigned sp) _ GL2 AH2 P9 S47 MU2 WM2 WOK2)|].

    destruct (W_STKSH L RNG _ _ m m1 lo (bv_unsigned sp) _ GZERRN_DEPTH_SA P13 P14 P1 P9 S47 LD MU1 WM1 WOK1)
      as (B1 & B2).
    assert (SK2 : GzDpostSeqA.shok psegsAS m2 (bv_unsigned sp - GZERRN_DEPTH_SA) GZERRN_DEPTH_SA).
    { apply (GzDpostSeqA.shok_agree psegsAS m1 m2 (bv_unsigned sp - GZERRN_DEPTH_SA) GZERRN_DEPTH_SA (conj B1 B2)).
      intros x Hx.
      assert (SD0 : 0 <= bv_unsigned sp - GZERRN_DEPTH_SA) by lia.
      assert (SD1 : 0 < GZERRN_DEPTH_SA) by lia.
      destruct (GzDpostSeqA.shrun_rep (bv_unsigned sp - GZERRN_DEPTH_SA) GZERRN_DEPTH_SA x SD0 SD1 Hx)
        as (y & Hy & ->).
      apply (C_APRES _ (bv_unsigned sp - 80) _ m1 m2 (shadow_of y) AP2 (GzDpostSeqA.sh_addrA y ltac:(lia))).
      - apply C_STKSH; lia.
      - intros [HX | HX].
        + destruct HX as (b0 & k0 & [<-|[]] & Lk0 & Hk0). rewrite Lkm in Lk0. injection Lk0 as <-.
          exact (A_OFFSH L RNG _ _ m1 km y HA1 INBm ltac:(lia) Hk0).
        + rewrite X1 in HX. exact (X_STKSH _ y HX ltac:(lia) eq_refl). }
    destruct SK2 as [C1 C2].
    exact (W_STKSH L RNG' _ _ m2 m' lo (bv_unsigned sp) _ GZERRN_DEPTH_SA C1 C2 AH2 P9 S47 LD MU2 WM2 WOK2).
  Qed.




  Lemma gze_route_nullA : forall (ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
                                  : word)
      (F : bvmap 5 word) (fc : bv 32) (L : alayout) (RNG : footprint) (m : mem) (st : PStateA) (d : DSA)
      (LB LBL : list ablk3) (FK : list ablock) (p : Z) (g : gzst) (lo B : Z) (kS : ablk3),
    0 < p -> In kS LBL -> LibBlkMapA.ab3_addr kS = p -> 248 <= LibBlkMapA.ab3_size kS -> gz_blkA m p ->
    rw_cells psegsAS m (p + 120) [GzStateP.c4 (gz_err g)] -> - 2 ^ 31 <= gz_err g < 2 ^ 31 ->
    rw_cells psegsAS m (p + 128) [GzStateP.c8 0] -> gz_msg_freed g = None ->
    cpreE GZERRN_DEPTH_SA Tg L RNG m st d LB LBL FK ra sp tp fc lo B ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.ImplA.implMDA RNG
      (ZHooksS.zliftS (ModelA.amallocD RESV) ModelA.afreeD ZHooksD.G0 (fun hk => GzErrorS.gz_msg_free_h hk g) d) st
      (cpostE GZERRN_DEPTH_SA ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 L RNG LB LBL FK lo B m d
         (GzOpenSA.gz_error_xA (bmapA (DState.d_blocks d) LBL) p g) (GzCloseCalleeSA.msg_freesA g)
         (fun m' => rw_cells psegsAS m' (p + 120) [GzStateP.c4 0] /\ rw_cells psegsAS m' (p + 128) [GzStateP.c8 0]))
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 p) (Z_to_bv 64 0) (Z_to_bv 64 0) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6
               s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 AddrAS.f_gz_error) fc None m (seg_rom psegsAS)).
  Proof.
    intros until kS. intros Hp IkS AkS SkS BLK C120 ER C128 EF PRE.
    unfold GzCloseCalleeSA.cpreA in PRE.
    pose proof (@ATOP_hi rc) as AHI.
    destruct (gze_entryA L RNG m st d LB LBL FK ra sp tp fc lo B p kS PRE IkS AkS SkS)
      as (MI & ST & LO80 & LOA & LD & FSTK & FIMG & SB & FPA & SEP & (HP0 & HPB) & HB).
    apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ZliftSKitA.zliftS_idleA (ModelA.amallocD RESV) ModelA.afreeD RNG _ ZHooksD.G0 _ tt d st);
      [unfold GzErrorS.gz_msg_free_h; rewrite EF; reflexivity|].
    unfold GzStateP.c4, GzStateP.c8 in C120, C128.
    eapply (gze_null_walkA RNG _ ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
              F fc m lo p (gz_err g) Hp ltac:(lia) ER C120 C128 MI ST LO80 LOA FSTK FIMG SB BLK FPA SEP).
    intros a0' a1' a2' a3' a4' m' MU WM MI' ST' C120' C128'. apply ExecF.evtF_done.
    unfold GzCloseCalleeSA.callee_postA. cbv beta iota.
    exists t0, t1, t2, a0', a1', a2', a3', a4', a5, a6, a7, t3, t4, t5, t6, F, fc, m', LBL.
    split; [reflexivity|].
    split.
    { unfold GzCloseCalleeSA.cpostA.
      assert (INBs : In (GzCallA.to_ablockS kS) (GzCallA.gz_blocksA LB LBL FK))
        by (unfold GzCallA.gz_blocksA; apply in_or_app; left; apply in_map; apply in_or_app; right; exact IkS).
      apply (gze_post_idleA L RNG m m' st d LB LBL FK ra sp tp fc lo B _
               [(bv_unsigned sp - 80, bv_unsigned sp); (p + 120, p + 124); (p + 128, p + 136)] PRE MU WM);
        [| | exact MI' | exact ST'].
      - unfold GzCallA.gz_wr_okA.
        apply Forall_cons; [cbn [fst snd]; left; lia|].
        apply Forall_cons; [cbn [fst snd]; right; exists kS; split; [exact INBs | lia]|].
        apply Forall_cons; [cbn [fst snd]; right; exists kS; split; [exact INBs | lia]|].
        apply Forall_nil.
      - unfold GzOpenSA.gz_error_xA.
        apply Forall_cons; [cbn [fst snd]; left; lia|].
        apply Forall_cons; [cbn [fst snd]; right; intros a Ha; left; lia|].
        apply Forall_cons; [cbn [fst snd]; right; intros a Ha; right; left; lia|].
        apply Forall_nil. }
    split.
    { unfold GzCloseCalleeSA.freed_postA, GzCloseCalleeSA.msg_freesA. rewrite EF.
      split; [destruct d; reflexivity|]. split; [intros x; reflexivity|].
      split; [intros k Hk _; exact Hk| intros x k _ Hk; exact Hk]. }
    unfold GzStateP.c4, GzStateP.c8. split; assumption.
  Qed.




  Lemma gze_route_keptA : forall (ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
                                  : word)
      (F : bvmap 5 word) (fc : bv 32) (L : alayout) (RNG : footprint) (m : mem) (st : PStateA) (d : DSA)
      (LB LBL : list ablk3) (FK : list ablock) (p : Z) (g : gzst) (lo B : Z) (kS : ablk3) (ma : Z),
    0 < p -> In kS LBL -> LibBlkMapA.ab3_addr kS = p -> 248 <= LibBlkMapA.ab3_size kS -> gz_blkA m p ->
    rw_cells psegsAS m (p + 120) [GzStateP.c4 (gz_err g)] -> gz_err g = Z_MEM_ERROR ->
    rw_cells psegsAS m (p + 128) [GzStateP.c8 ma] -> ma <> 0 -> 0 <= ma < 2 ^ 64 -> gz_msg_freed g = None ->
    cpreE GZERRN_DEPTH_SA Tg L RNG m st d LB LBL FK ra sp tp fc lo B ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.ImplA.implMDA RNG
      (ZHooksS.zliftS (ModelA.amallocD RESV) ModelA.afreeD ZHooksD.G0 (fun hk => GzErrorS.gz_msg_free_h hk g) d) st
      (cpostE GZERRN_DEPTH_SA ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 L RNG LB LBL FK lo B m d
         (GzOpenSA.gz_error_xA (bmapA (DState.d_blocks d) LBL) p g) (GzCloseCalleeSA.msg_freesA g)
         (fun m' => rw_cells psegsAS m' (p + 120) [GzStateP.c4 0] /\ rw_cells psegsAS m' (p + 128) [GzStateP.c8 0]))
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 p) (Z_to_bv 64 0) (Z_to_bv 64 0) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6
               s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 AddrAS.f_gz_error) fc None m (seg_rom psegsAS)).
  Proof.
    intros until ma. intros Hp IkS AkS SkS BLK C120 E4 C128 M0 Hma EF PRE.
    unfold GzCloseCalleeSA.cpreA in PRE.
    pose proof (@ATOP_hi rc) as AHI.
    destruct (gze_entryA L RNG m st d LB LBL FK ra sp tp fc lo B p kS PRE IkS AkS SkS)
      as (MI & ST & LO80 & LOA & LD & FSTK & FIMG & SB & FPA & SEP & (HP0 & HPB) & HB).
    apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ZliftSKitA.zliftS_idleA (ModelA.amallocD RESV) ModelA.afreeD RNG _ ZHooksD.G0 _ tt d st);
      [unfold GzErrorS.gz_msg_free_h; rewrite EF; reflexivity|].
    rewrite E4 in C120. unfold Z_MEM_ERROR in C120.
    unfold GzStateP.c4, GzStateP.c8 in C120, C128.
    eapply (gze_kept_walkA RNG _ ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
              F fc m lo p ma Hp ltac:(lia) M0 Hma C120 C128 MI ST LO80 LOA FSTK FIMG SB BLK FPA SEP).
    intros a0' a1' a2' a3' a4' m' MU WM MI' ST' C120' C128'. apply ExecF.evtF_done.
    unfold GzCloseCalleeSA.callee_postA. cbv beta iota.
    exists t0, t1, t2, a0', a1', a2', a3', a4', a5, a6, a7, t3, t4, t5, t6, F, fc, m', LBL.
    split; [reflexivity|].
    split.
    { unfold GzCloseCalleeSA.cpostA.
      assert (INBs : In (GzCallA.to_ablockS kS) (GzCallA.gz_blocksA LB LBL FK))
        by (unfold GzCallA.gz_blocksA; apply in_or_app; left; apply in_map; apply in_or_app; right; exact IkS).
      apply (gze_post_idleA L RNG m m' st d LB LBL FK ra sp tp fc lo B _
               [(bv_unsigned sp - 80, bv_unsigned sp); (p + 120, p + 124); (p + 128, p + 136)] PRE MU WM);
        [| | exact MI' | exact ST'].
      - unfold GzCallA.gz_wr_okA.
        apply Forall_cons; [cbn [fst snd]; left; lia|].
        apply Forall_cons; [cbn [fst snd]; right; exists kS; split; [exact INBs | lia]|].
        apply Forall_cons; [cbn [fst snd]; right; exists kS; split; [exact INBs | lia]|].
        apply Forall_nil.
      - unfold GzOpenSA.gz_error_xA.
        apply Forall_cons; [cbn [fst snd]; left; lia|].
        apply Forall_cons; [cbn [fst snd]; right; intros a Ha; left; lia|].
        apply Forall_cons; [cbn [fst snd]; right; intros a Ha; right; left; lia|].
        apply Forall_nil. }
    split.
    { unfold GzCloseCalleeSA.freed_postA, GzCloseCalleeSA.msg_freesA. rewrite EF.
      split; [destruct d; reflexivity|]. split; [intros x; reflexivity|].
      split; [intros k Hk _; exact Hk| intros x k _ Hk; exact Hk]. }
    unfold GzStateP.c4, GzStateP.c8. split; assumption.
  Qed.




  Lemma gze_route_freeA : forall (ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
                                  : word)
      (F : bvmap 5 word) (fc : bv 32) (L : alayout) (RNG : footprint) (m : mem) (st : PStateA) (d : DSA)
      (LB LBL : list ablk3) (FK : list ablock) (p : Z) (g : gzst) (lo B : Z) (kS km : ablk3) (b : N) (ma : Z),
    0 < p -> In kS LBL -> LibBlkMapA.ab3_addr kS = p -> 248 <= LibBlkMapA.ab3_size kS -> gz_blkA m p ->
    rw_cells psegsAS m (p + 120) [GzStateP.c4 (gz_err g)] -> - 2 ^ 31 <= gz_err g < 2 ^ 31 ->
    gz_err g <> Z_MEM_ERROR -> rw_cells psegsAS m (p + 128) [GzStateP.c8 ma] ->
    gz_msg_freed g = Some b -> GzCloseCalleeSA.ids_listedA d LBL [b] -> bmapA (DState.d_blocks d) LBL b = Some km ->
    LibBlkMapA.ab3_addr km = ma ->
    (LibBlkMapA.ab3_addr km + LibBlkMapA.ab3_size km <= p \/ p + 248 <= LibBlkMapA.ab3_addr km) ->
    cpreE GZERRN_DEPTH_SA Tg L RNG m st d LB LBL FK ra sp tp fc lo B ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.ImplA.implMDA RNG
      (ZHooksS.zliftS (ModelA.amallocD RESV) ModelA.afreeD ZHooksD.G0 (fun hk => GzErrorS.gz_msg_free_h hk g) d) st
      (cpostE GZERRN_DEPTH_SA ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 L RNG LB LBL FK lo B m d
         (GzOpenSA.gz_error_xA (bmapA (DState.d_blocks d) LBL) p g) (GzCloseCalleeSA.msg_freesA g)
         (fun m' => rw_cells psegsAS m' (p + 120) [GzStateP.c4 0] /\ rw_cells psegsAS m' (p + 128) [GzStateP.c8 0]))
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 p) (Z_to_bv 64 0) (Z_to_bv 64 0) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6
               s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 AddrAS.f_gz_error) fc None m (seg_rom psegsAS)).
  Proof.
    intros until ma. intros Hp IkS AkS SkS BLK C120 ER HE C128 EF IDL Lkm Akm APk PRE.
    unfold GzCloseCalleeSA.cpreA in PRE.
    pose proof (@ATOP_hi rc) as AHI. pose proof (@ATOP_lo rc) as ALO.
    pose proof HFDEPTH as HF0. pose proof HDEPTH as HD0.
    destruct (gze_entryA L RNG m st d LB LBL FK ra sp tp fc lo B p kS PRE IkS AkS SkS)
      as (MI & ST & LO80 & LOA & LD & FSTK & FIMG & SB & FPA & SEP & (HP0 & HPB) & HB).
    pose proof PRE as PRE0.
    destruct PRE0 as [(P1 & P2 & P3 & P4 & P5 & P6 & P7 & P8 & P9 & P10 & P11 & P12 & P13 & P14 & P15 & P16)
                      (X1 & X2 & X3 & X4 & X5 & X6 & X7 & X8 & X9 & X10 & X11 & X12 & X13 & X14)].
    pose proof (bv_unsigned_in_range _ sp) as SPR. unfold bv_modulus in SPR.

    pose proof (LibBlkMapA.bmapA_In _ _ _ _ Lkm) as INm.
    assert (INBm : In (GzCallA.to_ablockS km) (GzCallA.gz_blocksA LB LBL FK))
      by (unfold GzCallA.gz_blocksA; apply in_or_app; left; apply in_map; apply in_or_app; right; exact INm).
    pose proof (A_POS _ _ _ _ _ _ P1 INBm) as MPOS. cbn [GzCallA.to_ablockS OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ab_addr] in MPOS.
    destruct (HB km (in_or_app _ _ _ (or_intror INm))) as (KM0 & KM1 & KM2).
    assert (MA : 0 < ma < 2 ^ 64) by (unfold LibBlkMapA.ab3_addr, LibBlkMapA.ab3_size in Akm, KM1, KM2; lia).

    assert (MF : GzCloseCalleeSA.msg_freesA g = [b]) by (unfold GzCloseCalleeSA.msg_freesA; rewrite EF; reflexivity).
    rewrite MF.
    unfold GzErrorS.gz_msg_free_h. rewrite EF. cbv beta iota.
    unfold Z_MEM_ERROR in HE.
    unfold GzStateP.c4, GzStateP.c8 in C120, C128.

    apply implMDA_prefixE.
    eapply (gze_free_headA RNG _ ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
              F fc m lo p (gz_err g) ma Hp ltac:(lia) ER HE ltac:(lia) ltac:(lia) C120 C128 MI ST LO80 LOA FSTK FIMG
              SB BLK FPA SEP).
    intros m1 j8 MU1 WM1 MI1 ST1 FR1 C120a C128a. apply ExecF.evtF_done.
    destruct (gzerr_free_siteA L (Z_to_bv 64 0) (Z_to_bv 64 (bv_unsigned sp + -80)) X13
                ltac:(apply unsigned_lit; lia)) as (S0SP & ROW & R4K & RNE).

    eapply implMDA_thenE.
    { eapply HFREE with (L := L) (LB := LB) (LBL := LBL) (FK := FK) (lo := lo) (B := B) (b := b) (k := km).
      - exact IDL.
      - exact Lkm.
      - rewrite unsigned_lit by lia. symmetry. exact Akm.
      - exact S0SP.
      - exact ROW.
      - exact R4K.
      - exact RNE.
      - unfold GzCloseCalleeSA.cpreA.
        eapply (GzDpostSeqA.gz_call_pre_pushA psegsAS AddrAS.img_lo AddrAS.img_hi AHEAPS sched_rep rauxv_okA
                  sys_preA errno_preA sys_cellsA errno_addrA RATPA rt_cellsS glob_shzS atraces_okS aresv_okS
                  HPF L1 P_SYS P_ERRNO GZERRN_DEPTH_SA Tg FREE_DEPTH_SA 0 L RNG m m1 st d LB LBL FK
                  ra _ sp tp fc (bv_unsigned sp + -80) lo B PRE).
        + exact HF0.
        + lia.
        + lia.
        + lia.
        + replace (bv_unsigned sp - (bv_unsigned sp + -80)) with 80 by lia. reflexivity.
        + lia.
        + vm_compute. reflexivity.
        + split; [exact WM1|]. intros x Hx. apply MU1. cbn [outside]. split; [lia| exact I].
        + exact MI1.
        + replace (bv_unsigned sp + -80) with (bv_unsigned sp - 80) by lia. exact ST1. }

    intros [u d1] st1 RNG1 ms2 HP.
    unfold GzCloseCalleeSA.callee_postA in HP. cbv beta iota in HP.
    destruct HP as (t0a & t1a & t2a & a0a & a1a & a2a & a3a & a4a & a5a & a6a & a7a & t3a & t4a & t5a & t6a
                    & F1 & fc1 & m2 & LBL1 & E2 & CP1 & FP1 & _).
    subst ms2.
    rewrite (ret_pc_even (AddrAS.f_gz_error + 132) ltac:(lia) ltac:(vm_compute; reflexivity)).
    unfold GzCloseCalleeSA.cpostA in CP1.
    destruct (gze_free_midA L RNG RNG1 m m1 m2 st st1 d d1 LB LBL LBL1 FK ra sp tp fc fc1 lo B p kS km b (gz_err g) ma
                _ PRE IkS AkS SkS BLK Lkm APk MU1 WM1 FR1 ltac:(reflexivity) C120a C128a CP1)
      as (IkS1 & FR2 & C120b & C128b & BLK2 & FPA2 & FSTK2 & FIMG2 & MI2 & ST2).
    eapply (gze_free_tailA RNG1 _ sp gp tp t0a t1a t2a a0a a1a a2a a3a a4a a5a a6a a7a s7 s8 s9 s10 s11 t3a t4a t5a t6a
              ra s0 s1 s2 s3 s4 s5 s6 s7 j8 F1 fc1 m2 lo p (gz_err g) ma Hp ltac:(lia) C120b C128b MI2 ST2 FR2
              LO80 LOA ltac:(lia) FSTK2 FIMG2 BLK2 FPA2 SEP).
    intros a0' a1' a2' a3' a4' m' MU2 WM2 MI' ST' C120' C128'. apply ExecF.evtF_done.
    unfold GzCloseCalleeSA.callee_postA. cbv beta iota.
    exists t0a, t1a, t2a, a0', a1', a2', a3', a4', a5a, a6a, a7a, t3a, t4a, t5a, t6a, F1, fc1, m', LBL1.
    split; [reflexivity|].
    split.
    { unfold GzCloseCalleeSA.cpostA.
      exact (gze_fold_freeA L RNG RNG1 m m1 m2 m' st st1 d d1 LB LBL LBL1 FK ra sp tp fc fc1 lo B p g b km kS
               PRE IkS1 AkS SkS EF Lkm MU1 WM1 CP1 MU2 WM2 MI' ST'). }
    split; [exact FP1|].
    unfold GzStateP.c4, GzStateP.c8. split; assumption.
  Qed.




  Theorem gz_error_null_spec_zSA_at : @GzCloseCalleeAtSA.gz_error_null_spec_zSA_stmt_at rc AHEAPS apresS sched_rep sched_fp
    rauxv_okA sys_preA errno_preA sys_cellsA errno_addrA sys_fpA RATPA rt_cellsS glob_shzS atraces_okS aresv_okS RESV
    GZERRN_DEPTH_SA Tg.
  Proof.
    unfold GzCloseCalleeAtSA.gz_error_null_spec_zSA_stmt_at.
    intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
           F fc L RNG m st d LB LBL FK p ma g lo B Ha0 Hp Ha1 Ha2 C120 ER C128 MSG KS BLK APART MFL PRE.
    apply word_of_unsignedE in Ha0, Ha1, Ha2. subst a0 a1 a2.
    destruct KS as (kS & IkS & AkS & SkS).
    destruct (gze_route_splitA m _ g ma MSG) as [(M0 & EF & MF) | (b & s & km & EM & HE & EF & MF & Lkm & Akm)].
    - subst ma.
      exact (gze_route_nullA ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
               F fc L RNG m st d LB LBL FK p g lo B kS Hp IkS AkS SkS BLK C120 ER C128 EF PRE).
    - rewrite MF in MFL.
      exact (gze_route_freeA ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
               F fc L RNG m st d LB LBL FK p g lo B kS km b ma Hp IkS AkS SkS BLK C120 ER HE C128 EF MFL Lkm Akm
               (APART b s km EM Lkm) PRE).
  Qed.
End GzErrNullAtA.

Section GzErrNullAt0A.
  Context {rc : runConstT}.

  Variable AHEAPS : alayout -> footprint -> astateA -> list ablock -> mem -> Prop.
  Variable apresS : list ablock -> Z -> (Z -> Prop) -> mem -> mem -> Prop.
  Variable sched_rep : mem -> DSA -> Prop.
  Variable sched_fp : Z -> Prop.
  Variable rauxv_okA : mem -> Z -> Prop.
  Variable sys_preA : Z -> mem -> SysState.sysS -> word -> word -> Z -> Prop.
  Variable errno_preA : Z -> mem -> word -> word -> word -> Prop.
  Variable sys_cellsA : mem -> SysState.sysS -> Prop.
  Variable errno_addrA : word -> Z.
  Variable sys_fpA : Z -> Prop.
  Variable RATPA : Z.
  Variable rt_cellsS : mem -> Prop.
  Variable glob_shzS : mem -> Prop.
  Variable atraces_okS : alayout -> Prop.
  Variable aresv_okS : alayout -> Prop.
  Variable RESV : list (Z * Z).
  Variable gz_infrep : mem -> (N -> option ablk3) -> Z -> ZIface.zstrm -> InflateState.inflate_state -> Prop.
  Variables (FREE_DEPTH_SA IEND_DEPTH_SA GZERRN_DEPTH_SA : Z).

  #[local] Abbreviation call_preA :=
    (@GzCallA.gz_call_preA rc psegsAS AddrAS.img_lo AddrAS.img_hi AHEAPS sched_rep rauxv_okA
       sys_preA errno_preA errno_addrA RATPA rt_cellsS glob_shzS atraces_okS aresv_okS).
  #[local] Abbreviation call_postA :=
    (@GzCallA.gz_call_postA rc psegsAS AHEAPS apresS sched_rep sched_fp rauxv_okA sys_cellsA
       errno_addrA sys_fpA rt_cellsS glob_shzS).
  #[local] Abbreviation cpreE :=
    (@GzCloseCalleeSA.cpreA rc AHEAPS sched_rep rauxv_okA sys_preA errno_preA errno_addrA RATPA rt_cellsS glob_shzS
       atraces_okS aresv_okS).
  #[local] Abbreviation cpostE :=
    (@GzCloseCalleeSA.callee_postA rc AHEAPS apresS sched_rep sched_fp rauxv_okA sys_cellsA errno_addrA sys_fpA
       rt_cellsS glob_shzS).
  #[local] Abbreviation xsysA := (GzCallA.gz_xsysA sched_fp errno_addrA sys_fpA).
  #[local] Abbreviation bmapA := LibBlkMapA.bmapA.


  Hypothesis HPF : @GzCallA.GZA_PRE_FRAME rc psegsAS AddrAS.img_lo AddrAS.img_hi AHEAPS sched_rep rauxv_okA
                     sys_preA errno_preA errno_addrA RATPA rt_cellsS glob_shzS atraces_okS aresv_okS.
  Hypothesis L1 : GzCallA.GZA_SYS_PRE psegsAS sys_preA sys_cellsA.
  Hypothesis L2 : GzCallA.GZA_ERRNO_CELL psegsAS errno_preA errno_addrA.
  Hypothesis L3 : @GzCallA.GZA_AHEAP_BELOW rc AHEAPS.
  Hypothesis L4 : GzCallA.GZA_AHEAP_FP AHEAPS.
  Hypothesis L6 : GzCallA.GZA_RT_SHBASE psegsAS rt_cellsS.

  Hypothesis W_AHEAP : @GzCallA.GZA_AHEAP_WR rc psegsAS AHEAPS.
  Hypothesis W_RAUXV : @GzCallA.GZA_RAUXV_WR rc psegsAS AHEAPS rauxv_okA.
  Hypothesis W_SCHED : @GzCallA.GZA_SCHED_WR rc psegsAS AHEAPS sched_rep.
  Hypothesis W_SYS : @GzCallA.GZA_SYS_WR rc psegsAS AHEAPS sys_cellsA.
  Hypothesis W_ERRNO : @GzCallA.GZA_ERRNO_WR rc psegsAS AHEAPS errno_addrA RATPA.
  Hypothesis W_RT : @GzCallA.GZA_RT_WR rc psegsAS AHEAPS rt_cellsS.
  Hypothesis W_GLOB : @GzCallA.GZA_GLOB_WR rc psegsAS AHEAPS glob_shzS.
  Hypothesis W_STKSH : @GzCallA.GZA_STKSH_WR rc psegsAS AHEAPS.
  Hypothesis W_APRES : @GzCallA.GZA_APRES_WR rc psegsAS apresS.
  Hypothesis A_TRANS : GzCallA.GZA_APRES_TRANS apresS.
  Hypothesis A_MONO : GzCallA.GZA_APRES_MONO apresS.

  Hypothesis H_ROWE : forall L : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.alayout, atraces_okS L ->
    In [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AFREE_PC; AddrAS.f_gz_error + 132] (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.al_U L).

  Hypothesis HFREE : @GzCloseCalleeSA.free_spec_zSA_stmt rc AHEAPS apresS sched_rep sched_fp rauxv_okA sys_preA
    errno_preA sys_cellsA errno_addrA sys_fpA RATPA rt_cellsS glob_shzS atraces_okS aresv_okS RESV FREE_DEPTH_SA.

  Hypothesis HDEPTH : 80 + FREE_DEPTH_SA <= GZERRN_DEPTH_SA.


  Variable aclientS : list ablock -> Z -> Z -> Prop.
  Hypothesis P_SYS : GzCallA.GZA_SYS_PUSH psegsAS sys_preA.
  Hypothesis P_ERRNO : GzCallA.GZA_ERRNO_PUSH errno_preA.
  Hypothesis C_APRES : GzCallA.GZA_APRES_CLIENT psegsAS apresS aclientS.
  Hypothesis C_ABOVE : GzCallA.GZA_ACLIENT_ABOVE aclientS.
  Hypothesis X_BELOW : GzCallA.GZA_XSYS_BELOW sched_fp errno_addrA sys_fpA RATPA.
  Hypothesis C_HEAP : GzCallA.GZA_ACLIENT_HEAP aclientS.
  Hypothesis X_OFFH : GzCallA.GZA_AHEAP_OFF_XSYS AHEAPS sched_fp errno_addrA sys_fpA RATPA.
  Hypothesis C_STKSH : GzCallA.GZA_ACLIENT_STKSH aclientS.
  Hypothesis X_STKSH : GzCallA.GZA_XSYS_OFF_STKSH sched_fp errno_addrA sys_fpA RATPA.
  Hypothesis A_OFFSH : GzCallA.GZA_AHEAP_OFF_SHADOW AHEAPS.

  Hypothesis H_BLKSH : forall (L L' : alayout) (RNG RNG' : footprint) (s s' : astateA) (LBs LBs' : list ablock)
      (m m' : mem) (k : ablk3) (x : Z),
    AHEAPS L RNG s LBs m -> AHEAPS L' RNG' s' LBs' m' ->
    In (GzCallA.to_ablockS k) LBs -> In (GzCallA.to_ablockS k) LBs' ->
    LibBlkMapA.ab3_addr k <= x < LibBlkMapA.ab3_addr k + LibBlkMapA.ab3_size k ->
    m' (Mem.wa (shadow_of x)) = m (Mem.wa (shadow_of x)).

  Hypothesis HFDEPTH : 0 < FREE_DEPTH_SA.

  Hypothesis A_POS : GzCallA.GZA_AHEAP_POS AHEAPS.

  Corollary gz_error_null_spec_zSA_at0 : @GzCloseCalleeAtSA.gz_error_null_spec_zSA_stmt_at rc AHEAPS apresS sched_rep
    sched_fp rauxv_okA sys_preA errno_preA sys_cellsA errno_addrA sys_fpA RATPA rt_cellsS glob_shzS atraces_okS aresv_okS RESV
    GZERRN_DEPTH_SA 0.
  Proof. eapply gz_error_null_spec_zSA_at; try eassumption; lia. Qed.
End GzErrNullAt0A.
