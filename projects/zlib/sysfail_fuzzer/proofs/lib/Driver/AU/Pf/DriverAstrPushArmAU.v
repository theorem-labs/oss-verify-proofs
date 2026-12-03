(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrOperationsAU DriverAstrPushAcquireAU DriverAstrWantResultAU DriverAstrWantSlotAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import DriverAstrResetContextAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require PushEntryA DriverAstrPushAcquireAU PushSelectA PushBuffersA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require DriverRuntimeKitA DriverOperationsA DriverCloseSiteA WantResultA WantSlotA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Streams Require PushModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsGen.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
Import ListNotations. Local Open Scope Z_scope.

Section Push.
Context {rc : runConstT}.
Variable resv : list (Z*Z).
Definition returned F FB R d m sv r sx Rx ms :=
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk (ac_L F) R Rx /\
  arm_postSAU LR HP AI F FB 10%N d m sv (wz (ac_gp F)) (wz RATP_A) r sx Rx ms.

Definition staged_path := forall F FB R0 d0 m0 sv slot hn z ds pv sin sout R d s m c
 (t0 t1 t2 a4 a5 a6 a7 s8 t3 t4 t5 t6 : word) fr fc,
 B.ctx13 resv F FB sv -> DriverRuntimeKitA.kit m0 ->
 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk (ac_L F) R0 R ->
 B.st13c LR HP AI F FB R d s m c sv (wz hn) -> B.room13 d0 21 d ->
 presFA AI (arm_ctxA F FB) (winArmSAU F FB) m0 m ->
 B.src13 d c slot hn z ds pv (wz hn) -> frm0 fc ->
 0 < sin < 2^64 -> 0 < sout < 2^64 ->
 rw_cells psegsAUS m AddrAUS.d_sc_in [C8 (wz sin)] -> rw_cells psegsAUS m AddrAUS.d_sc_out [C8 (wz sout)] ->
 implMDA R (PushModel.live resv slot hn z ds d) s (returned F FB R0 d0 m0 sv)
   (MS (mkR (wz PushSelectA.staged) (wz (ac_s1 F)) (wz (ac_gp F)) (wz RATP_A)
            t0 t1 t2 (wz (ac_sp F)) (wz (ac_s1 F))
            (wz (V_A F)) (wz sin) (wz 8192) (wz 1) a4 a5 a6 a7
            (wz FB) (wz (shadow_of FB)) (wz FB) (wz 2) (wz pv) (wz PushSelectA.input_page) s8 (wz PushSelectA.output_page) (wz SHB) (wz (V_A F)) t3 t4 t5 t6)
       fr (wz AddrAUS.f_stage_bytes) fc None m (seg_rom psegsAUS)).

Theorem from_staging (close : DriverCloseSiteA.close_spec resv) (stage : staged_path) :
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrOperationsAU.operation resv 10%N.
Proof.
  intros F FB R d s lo mid sv ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 t3 t4 t5 t6 fr fc m
    ctx top fake fp (c & inv) len df fk di room nbits reserve -> -> f0 _ gz kit.
  match goal with |- implMDA _ _ _ _ ?ms => change (implMDA R
    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.op_def_push_r2 (amallocD resv) afreeD psa_so set_so_psa d) s (returned F FB R d m sv) ms) end.
  rewrite PushModel.split. eapply B.implMDA_bindD13.
  - unfold arm_regsSAU. rewrite <- PushEntryA.at_opcode.
    eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrPushAcquireAU.acquire resv close F FB R d s m c lo mid sv);
      first [exact ctx|exact top|exact fake|exact len|exact fp|exact reserve|exact inv|exact df|exact fk|exact kit|exact di|exact (proj2 room)|exact f0|idtac].
    all: pose proof room as ((_ & ticks & space) & _); unfold ARM_TICKS_MAX,ARM_OUT_MAX,ARM_NOTES_MAX in *;lia.
  - intros w dx sx Rx ms (low & middle & grown & pv & cx & mx & fx &
        (u0 & u1 & u2 & v1 & v2 & v3 & v4 & v5 & v6 & v7 & u3 & u4 & u5 & u6 & frx & ->) &
        frm & fpx & invx & frame & fkx & kept & good & mf & found).
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrWantResultAU.returned. rewrite (MState.ret_pc_even PushEntryA.returned) by (vm_compute;intuition congruence).
    assert (roomx : B.room13 d 21 dx) by exact (conj room (conj gz (conj mf good))).
    destruct (PushBuffersA.buffers F FB Rx dx sx mx cx invx) as (inp & out & sin & sout & sin_bounds & sout_bounds & in_cell & out_cell).
    pose proof fpx as (_ & _ & image & _).
    pose proof (B.minvc_meminv13 LR HP AI _ _ _ _ _ _ invx) as mi.
    destruct w as [[[[slot hn] z] ds]|].
    + cbn [fst snd OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrWantResultAU.handle] in found.
      destruct found as (ptr & small & nr & slot_at & address).
      cbn [fst snd OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrWantResultAU.number OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrWantSlotAU.frame] in frame. destruct frame as (driver & cell).
      rewrite PushModel.ready by assumption. apply B.implMDA_prefix13.
      eapply PushSelectA.scratch with (sin:=sin) (sout:=sout); [lia|lia|lia|exact mi|exact in_cell|exact out_cell|exact image| | | |].
      * intros zero;exfalso;lia.
      * intros _ zero;exfalso;lia.
      * intros _ _ zero;exfalso;lia.
      * intros _ _ _. apply ExecF.evtF_done. eapply (stage F FB R d m sv slot hn z ds pv sin sout Rx dx sx mx cx);
          first [exact (conj ctx (conj top (conj fake (conj len reserve))))|exact kit|exact grown|exact roomx|exact kept|exact frm|
                 exact (conj fpx (conj invx (conj (conj driver cell) fkx)))|
                 exact (conj ptr (conj eq_refl (conj small (conj nr (conj slot_at address)))))|
                 exact sin_bounds|exact sout_bounds|exact in_cell|exact out_cell].
    + cbn [fst OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrWantResultAU.handle] in found. subst pv.
      cbn [fst snd OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrWantResultAU.number OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrWantSlotAU.frame] in frame.
      destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrWantSlotAU.cell F FB Rx dx sx mx cx low middle sv ctx top fpx invx frame) as (word & _ & cell & _).
      change (PushModel.after_want resv None dx) with (@mret PStateA (Z*DS) (2,dx)).
      apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplAKit.implMDA_ret.
      eapply PushSelectA.scratch with (sin:=sin) (sout:=sout); [lia|lia|lia|exact mi|exact in_cell|exact out_cell|exact image| | | |].
      * intros _. apply ExecF.evtF_done.
        eapply (B.post13 LR HP AI F FB R Rx d dx sx m mx sv word (wz (ac_gp F)) (wz RATP_A) 2 21);
          [exact grown|exists cx;exact (conj fpx (conj invx (conj (conj (ex_intro _ low (ex_intro _ middle frame)) cell) fkx)))|
           exact frm|lia|exact kept|exact roomx|lia].
      * intros nonzero;exfalso;exact (nonzero eq_refl).
      * intros nonzero;exfalso;exact (nonzero eq_refl).
      * intros nonzero;exfalso;exact (nonzero eq_refl).
Qed.
End Push.
