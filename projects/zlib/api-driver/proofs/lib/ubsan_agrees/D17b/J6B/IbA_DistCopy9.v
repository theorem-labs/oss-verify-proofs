(* E24b, IbA_DistCopy9 (       ): the copy loop over        's relation. One trip from MATCH's head (room left:
   IbA_DistCopy7; window full: IbA_DistCopy8), then the loop against bwhile by the trips left (each trip moves a byte
   at least), ending at the dispatch (length 0, mode LEN) or at inf_leave (out() said stop in a ROOM). The leave's
   registers are stated as dc_out_post (have, left, ret); IbA_DistCopy turns them into ib_arm_post. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require AddrU.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.E1 Require Import SymEx2Expr SymEx2 MemRel.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState InflateArms InfBack.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6U Require Import Segs6u.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require ZArmsGen.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6B Require Import IbCtx6 IbLib6 IbPull6 IbA_DistS IbA_DistCopy0 IbA_DistCopy5
  IbA_DistCopy7 IbA_DistCopy8.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.PropExec.FPState}.
Section Loop.
  Variable v : ibcv.
  Hypothesis C : ibctx v.

  (** inf_leave after out() said stop: what the machine has there *)
  Definition dc_out_post (b2 : ibst) (M R' M' : _) (pc' : Z) : Prop :=
    ib_mframe v M M' /\ pc' = pcb_leave /\ (exists I2, IBMEM v b2 I2 M') /\ IBFIX v R'
    /\ getr R' 10 = zw (ir_have (w_r (b_w b2))) /\ getr R' 20 = zw (ir_left (w_r (b_w b2)))
    /\ getr R' 26 = zw (ir_ret (w_r (b_w b2)))
    /\ getr R' 18 = zw (if ir_ret (w_r (b_w b2)) =? Z_STREAM_END then 1 else 0).

  (** ib_arm_post with dc_out_post at the leave *)
  Definition dc_arm_post (res : @bres ZArmsGen.ib_inst ZArmsGen.ib_outst unit) (M R' M' : _) (pc' : Z) : Prop :=
    match res with
    | BOk _ _ b' => ib_mframe v M M' /\ pc' = pcb_disp /\ (exists I0', IBMEM v b' I0' M') /\ IBFIX v R'
                  /\ IBVARS v (b_w b') R' /\ getr R' 11 = zw (is_mode (w_s (b_w b')))
    | BOut _ b' => dc_out_post b' M R' M' pc'
    end.

  Lemma dc_arm_post_pre : forall res (M M1 : word -> option byte) R' M' pc', ib_mframe v M M1 ->
    dc_arm_post res M1 R' M' pc' -> dc_arm_post res M R' M' pc'.
  Proof.
    intros res M M1 R' M' pc' MF P. destruct res as [u b' | b']; destruct P as (MF' & P);
      (split; [exact (ib_mframe_trans v _ _ _ MF MF') | exact P]).
  Qed.

  (** one trip from MATCH's head *)
  Lemma dc_trip : forall (b : ibst) (I0 : Z) (R : bvmap 5 word) (M : word -> option byte),
    IBMEM v b I0 M -> IBFIX v R -> IBVARS v (b_w b) R -> DI v b ->
    cell s6u_segs M (bc_S v + 108) 4 (is_length (w_s (b_w b))) ->
    cell s6u_segs M (bc_S v + 112) 4 (is_offset (w_s (b_w b))) ->
    exists R' M' pc', msteps s6u_segs (mkst R (zw dist_M) M s6u_rom) (mkst R' (zw pc') M' s6u_rom)
      /\ match dc_body b with
         | BOk _ _ b2 => dc_post v b b2 M R' M' pc'
         | BOut _ b2 => dc_out_post b2 M R' M' pc'
         end.
  Proof.
    intros b I0 R M HM HF HV HD C92 C96.
    pose proof HD as (_ & _ & _ & _ & _ & D5 & _).
    destruct (Z.eq_dec (ir_left (w_r (b_w b))) 0) as [L0|L1].
    - exact (dc_trip_room v C b I0 R M HM HF HV HD L0 C92 C96).
    - rewrite dc_body_eq, (room_left b L1). cbv beta iota.
      exact (dc_trip_left v C b I0 R M HM HF HV HD ltac:(lia) C92 C96).
  Qed.

  (** the loop, by the trips left *)
  Lemma dc_loop : forall (n : nat) (F : Z) (b : ibst) (I0 : Z) (R : bvmap 5 word) (M : word -> option byte),
    IBMEM v b I0 M -> IBFIX v R -> IBVARS v (b_w b) R -> DI v b ->
    cell s6u_segs M (bc_S v + 108) 4 (is_length (w_s (b_w b))) ->
    cell s6u_segs M (bc_S v + 112) 4 (is_offset (w_s (b_w b))) ->
    is_length (w_s (b_w b)) <= Z.of_nat n -> Z.of_nat n < F ->
    exists R' M' pc', msteps s6u_segs (mkst R (zw dist_M) M s6u_rom) (mkst R' (zw pc') M' s6u_rom)
      /\ dc_arm_post (bwhile F dc_cond dc_body b) M R' M' pc'.
  Proof.
    induction n as [|n IH]; intros F b I0 R M HM HF HV HD C92 C96 Hn HFn.
    { exfalso. destruct HD as (HL & _). lia. }
    pose proof HD as (HL & _).
    rewrite (dbwhile_trip F b ltac:(lia) ltac:(lia)).
    destruct (dc_trip b I0 R M HM HF HV HD C92 C96) as (R1 & M1 & pc1 & MS1 & P1).
    destruct (dc_body b) as [[] b2 | b2] eqn:EB.
    - destruct P1 as (MF1 & (I2 & HM2) & HF2 & HV2 & C92' & C96' & Hlt & Pm & Pd).
      destruct (Z.eq_dec (is_length (w_s (b_w b2))) 0) as [Z0|NZ].
      + rewrite (dbwhile_done (F - 1) b2 Z0). destruct (Pd Z0) as (-> & Q11).
        exists R1, M1, pcb_disp. split; [exact MS1|]. unfold dc_arm_post.
        split; [exact MF1|]. split; [reflexivity|]. split; [exists I2; exact HM2|].
        split; [exact HF2|]. split; [exact HV2 | exact Q11].
      + destruct (Pm NZ) as (-> & DI2).
        destruct (IH (F - 1) b2 I2 R1 M1 HM2 HF2 HV2 DI2 C92' C96' ltac:(lia) ltac:(lia))
          as (R' & M' & pc' & MS' & P').
        exists R', M', pc'. split; [exact (msteps_trans s6u_segs _ _ _ MS1 MS')|].
        exact (dc_arm_post_pre _ _ _ _ _ _ MF1 P').
    - exists R1, M1, pc1. split; [exact MS1 | exact P1].
  Qed.

  (** dc_pre gives the loop's invariant *)
  Lemma dc_pre_DI : forall (b : ibst) (I0 : Z) (R : bvmap 5 word) (M : word -> option byte),
    dc_pre v b I0 R M -> DI v b.
  Proof.
    intros b I0 R M [HM HF HV Hm Clen Coff Hlen Hoff Hfar
                     [Hin Hh Hb Hwl Hwb Hput Hlf Hpl Hws Hwh Hn Hz (Ht & Hc & Hhh) Hct]].
    unfold DI, DI0. split; [lia|]. split; [exact Hm|]. split; [exact Hoff|]. split; [exact Hfar|].
    split; [exact Hput|]. split; [exact Hlf|]. split; [exact Hpl|]. split; [lia|]. split; [lia|].
    split; [exact Hwh|]. split; [exact Hwl|]. split; [exact Hwb|]. split; [exact Ht|]. split; [lia | exact Hhh].
  Qed.
End Loop.
End FXG.
