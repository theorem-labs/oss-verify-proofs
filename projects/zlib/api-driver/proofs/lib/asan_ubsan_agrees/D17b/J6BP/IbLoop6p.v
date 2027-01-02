(* ZIB_P, P-TOP (g-residue): inflateBack's for (;;) on the plain image, the P twin of             (       ). One
   trip = the arm of the mode (from its entry pcb_arm m) against back_step; the loop = trips until the first BOut (at
   inf_leave), by the measure back_mu (InfBackFuelInst.back_step_fuel), with the invariant ib_inv = the walk's relation
   + bk_finv + bk_xinv. The arms not yet proved on P (LEN,        ; TABLE, mmap-port) enter as Section hypotheses with
   J6B's statements on P. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState InflateArms InfBack InflateInv
  InfBackMu InfBackX InfBackFuelInst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require DPImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P Require Import Segs6p Callee6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflRod6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require ZArmsGen.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6BP Require Import IbCtx6p IbLib6p IbArmL6p IbA_Typep IbA_Type4p IbA_Stored4p
  IbA_Stored5p IbA_Donep IbDisp6p.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Lemma back_mu_nonneg : forall b, bk_finv b -> 0 <= back_mu b.
Proof.
  intros b F. unfold bk_finv in F. cbv zeta in F. destruct F as (Fh0 & _ & Fb & _).
  pose proof (zlength_nonneg (snd (b_i b))) as Zn.
  assert (Hp : 0 <= back_pend b) by (unfold back_pend; destruct (fst (b_i b)); lia).
  unfold back_mu. destruct (_ || _); lia.
Qed.

Section Loop.
  Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.
  Variable v : ibcv.
  Hypothesis C : ibctx v.
  Hypothesis MEMCPY : memcpy_run6p.
  (* the caller's window is SC_WIN = 32 KiB (dsl.c's sc_win) *)
  Hypothesis WN32 : bc_WN v = 32768.
  (* BK_EXTRA (model only): back_step keeps bk_xinv *)
  Hypothesis XINV : back_step_xinv_stmt.
  (* LEN's arm (       's, J6B's LEN_ARM on P) *)
  Hypothesis LEN_ARM : forall (b : ibst) (I0 : Z) (R : bvmap 5 word) (M : word -> option byte),
    IBMEM v b I0 M -> IBFIX v R -> IBVARS v (b_w b) R -> is_mode (w_s (b_w b)) = LEN ->
    bk_finv b -> bk_xinv b -> mapped M (bc_sp v - IB_FRAME - 4096) 4096 ->
    exists R' M' pc', msteps DPImg.psegs (mkst R (zw (pcb_arm LEN)) M s6p_rom) (mkst R' (zw pc') M' s6p_rom)
      /\ ib_arm_post v (back_step ZArmsGen.ib_in ZArmsGen.ib_out b) M R' M' pc'.
  (* TABLE's arm (mmap-port's, J6B's IbA_TabArm.tab_step on P; inflate_table's contract is inside it) *)
  Hypothesis TAB_STEP : forall (b : ibst) (I0 : Z) (R : bvmap 5 word) (M : word -> option byte),
    IBMEM v b I0 M -> IBFIX v R -> IBVARS v (b_w b) R -> is_mode (w_s (b_w b)) = TABLE ->
    0 <= ir_bits (w_r (b_w b)) < 64 -> 0 <= ir_hold (w_r (b_w b)) < 2 ^ ir_bits (w_r (b_w b)) ->
    SA v b -> mapped M (bc_sp v - IB_FRAME - 4096) 4096 -> snd (ZArmsGen.ib_in (b_i b)) = [] ->
    exists R' M' pc', msteps DPImg.psegs (mkst R (zw (pcb_arm TABLE)) M s6p_rom) (mkst R' (zw pc') M' s6p_rom)
      /\ ib_arm_postL v (back_step ZArmsGen.ib_in ZArmsGen.ib_out b) M R' M' pc'.

  (** the loop's invariant at an arm's entry *)
  Definition ib_inv (b : ibst) (I0 : Z) (R : bvmap 5 word) (M : word -> option byte) : Prop :=
    IBMEM v b I0 M /\ IBFIX v R /\ IBVARS v (b_w b) R /\ bk_finv b /\ bk_xinv b
    /\ mapped M (bc_sp v - IB_FRAME - 4096) 4096.

  Lemma sa_of_inv : forall b, bk_finv b -> bk_xinv b -> SA v b.
  Proof.
    intros b F X. unfold bk_finv in F. unfold bk_xinv in X. cbv zeta in F, X.
    destruct F as (Fh0 & Fhp & Fb & Fh & Fnx & Fin & Fbs & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Fp & Fl & Fpl & _).
    destruct X as (Xws & Xwl & Xwb & _ & Xbl & Xt & Xc & Xh & _).
    pose proof (zlength_nonneg (snd (b_i b))) as Zn.
    assert (Hp : 0 <= back_pend b) by (unfold back_pend; destruct (fst (b_i b)); lia).
    unfold SA. repeat apply conj; try lia.
    - intros j Hj. apply Xwb.
    - intros j Hj. apply Fin. lia.
    - exact Fbs.
  Qed.

  (** one trip: the mode's arm, from its entry, against back_step *)
  Lemma ib_trip : forall (b : ibst) (I0 : Z) (R : bvmap 5 word) (M : word -> option byte),
    ib_inv b I0 R M ->
    exists R' M' pc',
      msteps DPImg.psegs (mkst R (zw (pcb_arm (is_mode (w_s (b_w b))))) M s6p_rom) (mkst R' (zw pc') M' s6p_rom)
      /\ ib_arm_postL v (back_step ZArmsGen.ib_in ZArmsGen.ib_out b) M R' M' pc'.
  Proof.
    intros b I0 R M (HM & HF & HV & F & X & Hcs).
    pose proof (sa_of_inv b F X) as HS.
    pose proof F as F'. unfold bk_finv in F'. cbv zeta in F'.
    destruct F' as (Fh0 & Fhp & Fb & Fh & Fnx & Fin & Fbs & Fm & _).
    pose proof X as X'. unfold bk_xinv in X'. cbv zeta in X'.
    destruct X' as (_ & _ & _ & _ & Xbl & _ & _ & _ & Xin & Xla & _).
    destruct Fm as [Hm | [Hm | [Hm | [Hm | [Hm | Hm]]]]]; rewrite Hm.
    - destruct (type_arm v C b I0 R M HM HF HV Hm ltac:(destruct Xla as [E|E]; rewrite E; lia) Fb Fh
                  ltac:(intros j Hj; apply Fin; lia) Fbs Xbl) as (R' & M' & pc' & MS & P).
      exists R', M', pc'. split; [exact MS | left; exact P].
    - destruct (sto_arm v C MEMCPY b I0 R M HM HF HV Hm Fb Fh HS) as (R' & M' & pc' & MS & P).
      exists R', M', pc'. split; [exact MS | left; exact P].
    - destruct (TAB_STEP b I0 R M HM HF HV Hm Fb Fh HS Hcs
                  ltac:(destruct Xin as [E | (Ht & _)]; [exact E | rewrite Hm in Ht; discriminate Ht]))
        as (R' & M' & pc' & MS & P).
      exists R', M', pc'. split; [exact MS | exact P].
    - destruct (LEN_ARM b I0 R M HM HF HV Hm F X Hcs) as (R' & M' & pc' & MS & P).
      exists R', M', pc'. split; [exact MS | left; exact P].
    - destruct (done_arm v b I0 R M HM HF HV Hm) as (R' & M' & pc' & MS & P).
      exists R', M', pc'. split; [exact MS | left; exact P].
    - destruct (bad_arm v b I0 R M HM HF HV Hm) as (R' & M' & pc' & MS & P).
      exists R', M', pc'. split; [exact MS | left; exact P].
  Qed.

  (** the loop: trips until the first BOut, at inf_leave (s8 not asked there: IBFIXL) *)
  Lemma ib_loop : forall (n : nat) (F : Z) (b : ibst) (I0 : Z) (R : bvmap 5 word) (M : word -> option byte),
    ib_inv b I0 R M -> back_mu b < Z.of_nat n -> Z.of_nat n <= F ->
    exists R' M' bp b',
      msteps DPImg.psegs (mkst R (zw (pcb_arm (is_mode (w_s (b_w b))))) M s6p_rom) (mkst R' (zw pcb_leave) M' s6p_rom)
      /\ ib_mframe v M M'
      /\ back_loop ZArmsGen.ib_in ZArmsGen.ib_out F b = b'
      /\ bk_finv bp /\ bk_xinv bp /\ back_step ZArmsGen.ib_in ZArmsGen.ib_out bp = BOut bool b'
      /\ (exists I1, IBMEM v b' I1 M') /\ IBFIXL v R' /\ IBVARSL v (b_w b') R'
      /\ getr R' 25 = zw (ir_ret (w_r (b_w b')))
      /\ getr R' 8 = zw (if ir_ret (w_r (b_w b')) =? Z_STREAM_END then 1 else 0).
  Proof.
    induction n as [|n IH]; intros F b I0 R M HI Hmu HF.
    { exfalso. destruct HI as (_ & _ & _ & Fb & _). pose proof (back_mu_nonneg b Fb). lia. }
    destruct (ib_trip b I0 R M HI) as (R1 & M1 & pc1 & MS1 & P).
    pose proof HI as (HM & HF0 & HV & Fb & Xb & Hcs).
    unfold back_loop. rewrite iterZ_step by lia.
    destruct (back_step ZArmsGen.ib_in ZArmsGen.ib_out b) as [x b1 | b1] eqn:EB.
    - (* a trip that goes on *)
      destruct (back_step_fuel b b1 x Fb EB) as (Fb1 & Hmu1).
      pose proof (XINV b b1 x Fb Xb EB) as Xb1.
      assert (Hcs1 : forall MM, ib_mframe v M MM -> mapped MM (bc_sp v - IB_FRAME - 4096) 4096)
        by (intros MM MF y Hy; apply (proj1 MF), Hcs, Hy).
      destruct P as [(MF1 & P) | (Hpc & MF1 & P)].
      + (* back at the dispatch *)
        destruct P as (-> & (I1 & HM1) & HF1 & HV1 & G10).
        pose proof Fb1 as Fb1'. unfold bk_finv in Fb1'. cbv zeta in Fb1'.
        destruct Fb1' as (_ & _ & _ & _ & _ & _ & _ & Fm1 & _).
        pose proof C as C'. destruct C' as [_ Csp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _].
        destruct Csp as (Csp1 & Csp2 & Csp3 & Csp4).
        pose proof HM1 as HM1'. destruct HM1' as [Mrod1 _ _ _ _ _ _ _ _ _ _ _ _ _ Mfr1 _ _ _ _ _ _].
        destruct Mfr1 as (_ & _ & _ & _ & _ & _ & F112 & _ & _ & _ & _ & _ & _ & _ & _ & F104).
        pose proof HF1 as (F2 & _).
        destruct (ib_disp (is_mode (w_s (b_w b1))) R1 M1 (bc_sp v - IB_FRAME) Fm1 Mrod1 F2 G10
                    ltac:(unfold IB_FRAME in *; lia) F112 F104) as (R2 & MSd & _ & _ & FR2).
        assert (HF2 : IBFIX v R2) by (unfold IBFIX in *; rewrite !FR2 by reflexivity; exact HF1).
        assert (HV2 : IBVARS v (b_w b1) R2) by (unfold IBVARS in *; cbv zeta in *; rewrite !FR2 by reflexivity; exact HV1).
        destruct (IH (F - 1) b1 I1 R2 M1 (conj HM1 (conj HF2 (conj HV2 (conj Fb1 (conj Xb1 (Hcs1 M1 MF1))))))
                    ltac:(lia) ltac:(lia))
          as (R' & M' & bp & b' & MS & MF & EL & Fbp & Xbp & EBp & POST).
        exists R', M', bp, b'.
        split; [exact (msteps_trans DPImg.psegs _ _ _ MS1 (msteps_trans DPImg.psegs _ _ _ MSd MS))|].
        split; [exact (ib_mframe_trans v _ _ _ MF1 MF)|].
        split; [unfold back_loop in EL; exact EL|].
        split; [exact Fbp|]. split; [exact Xbp|]. split; [exact EBp | exact POST].
      + (* TABLE's fall into LEN's arm *)
        destruct P as ((I1 & HM1) & HF1 & HV1 & Hlen). subst pc1.
        destruct (IH (F - 1) b1 I1 R1 M1 (conj HM1 (conj HF1 (conj HV1 (conj Fb1 (conj Xb1 (Hcs1 M1 MF1))))))
                    ltac:(lia) ltac:(lia))
          as (R' & M' & bp & b' & MS & MF & EL & Fbp & Xbp & EBp & POST).
        rewrite Hlen in MS.
        exists R', M', bp, b'.
        split; [exact (msteps_trans DPImg.psegs _ _ _ MS1 MS)|].
        split; [exact (ib_mframe_trans v _ _ _ MF1 MF)|].
        split; [unfold back_loop in EL; exact EL|].
        split; [exact Fbp|]. split; [exact Xbp|]. split; [exact EBp | exact POST].
    - (* the first BOut: inf_leave *)
      destruct P as [(MF1 & P) | (_ & _ & P)]; [| destruct P].
      destruct P as (-> & HM1 & HF1 & HV1 & G25 & G8).
      exists R1, M1, b, b1. split; [exact MS1|]. split; [exact MF1|]. split; [reflexivity|].
      split; [exact Fb|]. split; [exact Xb|]. split; [exact EB|].
      split; [exact HM1|]. split; [exact HF1|]. split; [exact HV1|]. split; [exact G25 | exact G8].
  Qed.
End Loop.
