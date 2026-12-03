(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import DriverAstrResetContextAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DeflatePrimeBodyA DeflateParamsStepsAU
  DeflateParamsBranchesAU DriverAstrScopedOperationAU DriverAstrDeflateParamsCallerAU DriverAstrDeflateParamsScopeAU
  DriverAstrTeardownAU PushBuffersA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require DriverCloseSiteA DriverDispatchA DriverRuntimeKitA ArmLocalKitSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DeflateBlockModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import BlkDef.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim.
Import ListNotations. Local Open Scope Z_scope.

Section Caller.
Context {rc:runConstT} (resv:list (Z*Z)).
Local Notation MDZ := (DslMonad.MD PStateA aptrA zt zobj Z).
Local Notation defh := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.defh.
Local Notation params := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.op_def_params_r2.
Local Notation ctx := (DeflatePrimeBodyA.ctx09 resv).
Local Notation grow := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk.
Local Notation scope := DriverAstrDeflateParamsScopeAU.frame.

Definition after_choices : option defh -> N -> N -> zt -> MDZ :=
  ltac:(let body:=eval unfold params in (params (amallocD resv) afreeD psa_so set_so_psa) in
    lazymatch body with bindD _ ?select => refine (fun w => _);
      let level:=eval cbv beta iota zeta in (select w) in
      lazymatch level with bindD _ ?choose => refine (fun lv => _);
        let strat:=eval cbv beta iota zeta in (choose lv) in
        lazymatch strat with bindD _ ?choose => refine (fun st => _);
          let read:=eval cbv beta iota zeta in (choose st) in
          lazymatch read with bindD _ ?k => exact k end end end end).

Definition change_params idx hn z ds lv st (t:zt) : MDZ :=
  ltac:(let body:=eval cbv beta iota zeta delta [after_choices] in
           (after_choices (Some (idx,hn,z,ds)) (Z.to_N lv mod 11)%N (Z.to_N st mod 5)%N t) in
    lazymatch body with if _ then _ else ?k => exact k end).

Definition returned F FB R0 d0 m0 sv r sx Rx ms :=
  grow (ac_L F) R0 Rx /\ arm_postSAU LR HP AI F FB 4%N d0 m0 sv (wz (ac_gp F)) (wz RATP_A) r sx Rx ms.

Definition selected := forall F FB R0 d0 m0 sv R d s m c idx hn z ds pv lv st output
    (ra t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6:word) fr fc,
  ctx F FB sv -> grow (ac_L F) R0 R -> scope F FB R d s m c sv (wz hn) (wz 0) (wz 0) ->
  presFA AI (arm_ctxA F FB) (winArmSAU F FB) m0 m -> DeflatePrimeBodyA.room09 d0 21 d -> dblk d ->
  DeflatePrimeBodyA.src09 d c idx hn z ds pv (wz hn) -> frm0 fc -> DriverRuntimeKitA.kit m ->
  0<=lv<256 -> 0<=st<256 -> zt_out_ok (d_t d)=true -> 0<output<2^64 ->
  rw_cells psegsAUS m AddrAUS.d_sc_out [C8 (wz output)] ->
  rw_cells psegsAUS m (ac_s1 F+88) [C8 (wz (V_A F))] ->
  implMDA R (change_params idx hn z ds lv st (d_t d) d) s (returned F FB R0 d0 m0 sv)
    (MS (arm_regsSAU F FB (wz 2) ra (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 (wz 4)
           a1 a2 a3 a4 a5 a6 a7 (wz pv) (wz (FB+416)) (wz (FB+432)) (wz lv) (wz SHB) (wz st) t3 t4 t5 t6)
        fr (wz DeflateParamsBranchesAU.load_output) fc None m (seg_rom psegsAUS)).

Local Lemma native_close : DriverCloseSiteA.close_spec resv.
Proof. exact (DriverAstrTeardownAU.close resv). Qed.

Theorem operation (run:selected) : DriverAstrScopedOperationAU.at_dispatch resv DeflateBlockModel.blocks 4%N.
Proof.
  intros F FB R0 d0 s0 lo mid sv ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s6 s7 s8 s9
    t3 t4 t5 t6 fr fc m0 ok top fake fp inv count (df & _ & _) fk di (room & block) bits reserved -> -> frm cap (gz & absent) kit.
  eapply (DriverAstrDeflateParamsCallerAU.enter resv native_close F FB R0 d0 s0 m0 lo mid sv
    ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 t3 t4 t5 t6 fr fc after_choices (returned F FB R0 d0 m0 sv));
    [exact (conj ok (conj top (conj fake (conj count reserved))))|exact fp|exact inv|exact df|exact fk
    |exact di|exact block|exact room|exact gz|exact frm|exact kit|].
  intros w d s R m c pv hw lv st fc' ms grown frm' state kept budget blocks found levels strategies saved ret.
  destruct ret as (link & u0 & u1 & u2 & v1 & v2 & v3 & v4 & v5 & v6 & v7 & u3 & u4 & u5 & u6 & fr' & ->).
  assert (context:ctx F FB sv) by exact (conj ok (conj top (conj fake (conj count reserved)))).
  destruct (DriverAstrDeflateParamsScopeAU.open_scope resv F FB R d s m c sv hw context state)
    as (b1 & b2 & w1 & w2 & loF & hiF & loS & hiS & apart & mi & c1 & c2 & c3 & c4 & r1 & r2 & r3 & r4 & open).
  apply B.implMDA_prefix13. unfold arm_regsSAU.
  eapply DeflateParamsStepsAU.open_cells;try eassumption.
  intros mx mu mono mix sh1 x sh2 y. destruct (open mx mu mono mix sh1 x sh2 y) as (current & more).
  pose proof (B.presFA_trans13 AI _ _ _ _ _ kept more) as all_kept.
  assert (ptr:0<=pv<2^64).
  { destruct w as [[[[i n] zs] ds]|]; [destruct found as (p & _);lia|change (pv=0) in found;lia]. }
  eapply DeflateParamsBranchesAU.handle_branch; [exact ptr| |].
  - intro zero. destruct w as [[[[i n] zs] ds]|].
    { destruct found as (p & _);lia. }
    destruct (DriverAstrDeflateParamsScopeAU.close_scope resv F FB R d s mx c sv hw _ _ context current)
      as (b1' & b2' & loS' & hiS' & valid & c1' & c2' & r1' & r2' & close).
    eapply DeflateParamsBranchesAU.close_cells;try eassumption.
    intros my closed mono' miy sh1' sh2' word. destruct (close my closed mono' miy sh1' sh2') as (last & leave).
    apply ExecF.evtF_done.
    match goal with |- implMDA _ _ _ _ ?machine =>
      change (implMDA R (@mret PStateA (Z*DS) (2,d)) s (returned F FB R0 d0 m0 sv) machine) end.
    apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplAKit.implMDA_ret,ExecF.evtF_done.
    eapply (B.post13 LR HP AI F FB R0 R d0 d s m0 my sv hw _ _ 2 21);
      [exact grown|exists c;exact last|exact frm'|lia|eapply B.presFA_trans13;eassumption|exact budget|lia].
  - intro nonzero. destruct w as [[[[idx hn] z] ds]|]; [|exfalso;exact (nonzero found)].
    change (DeflatePrimeBodyA.src09 d c idx hn z ds pv hw) in found.
    pose proof (proj1 (proj2 found)) as eq_hw. subst hw.
    pose proof (proj1 (proj2 current)) as opened.
    destruct (PushBuffersA.buffers F FB R d s mx c opened) as (_ & out & input & output & _ & positive & _ & cell).
    apply ExecF.evtF_done. unfold after_choices. rewrite out. cbn [negb].
    eapply (run F FB R0 d0 m0 sv R d s mx c idx hn z ds pv lv st output);
      first [exact context|exact grown|exact current|exact all_kept|exact budget|exact blocks|exact found|exact frm'
            |exact levels|exact strategies|exact out|exact positive|exact cell|idtac].
    + eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.DriverDispatchA.exit_kit_keep;
        [exact kit|exact all_kept|exact (B.minvc_glob13 LR HP AI _ _ _ _ _ _ opened)].
    + eapply rw_cells_transport;[exact saved|exact mu|exact mono|].
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmLocalKitSA.slot_bandsA FB fake) as (fb & fh & sb & sh & rest).
      pose proof ok as (_ & base & stack & limit & _). pose proof (@ATOP_lo rc).
      unfold SAU_DS_FRAME,ARM_STACK_A in *. cbn [disjoint_from cells_size csize]. repeat split;first [exact I|left;lia|right;lia].
Qed.
End Caller.
