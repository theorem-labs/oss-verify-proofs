(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require PushSelectA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrCallsAU DriverAstrInflatePushInputAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import DriverAstrResetContextAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrInflatePushInputAU PushReadEntryA SAU_A16_sites CoreCallsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require BoundedReadAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ProgramInputA LocalCursorA DriverDispatchA DriverRuntimeKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require BoundedRunA ModelFrameA SA_A26_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require ArmKit25SA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import H_u16 H_bounded U_u8.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmKitPA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require MState.
Import ListNotations.
Open Scope Z_scope.
Module Input := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrInflatePushInputAU.
Module Read := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.PushReadEntryA.
Module C := Input.C.
Module Guard := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.PushSelectA.
Module Cursor := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LocalCursorA.
Module Bound := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.BoundedRunA.
Section ReadCapacity.
Context {rc:runConstT}.
Variable resv:list (Z*Z).

Lemma preserve_buffers F fb sv m mx input output bytes depth :
  C.ctx23 resv F fb sv -> Input.buffers F m input output bytes -> 0<=depth<=32768 ->
  munch (Cursor.operand_writes F depth) m mx -> wmono psegsAUS m mx ->
  Input.buffers F mx input output bytes.
Proof.
  intros (ctx & top & fake & _) (ir & outr & img & floor & separate & ci & co & size & byte & contents) dep writes mono.
  pose proof ctx as (_ & stacklo & stack & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & vmimg & _).
  unfold SAU_DS_FRAME in top. unfold ARM_STACK_A in stack. pose proof (@ATOP_lo rc) as atop;unfold ATOP_MIN in atop.
  assert (apart : forall a n, a+n<=ac_lo F -> (a+n<=V_A F \/ V_A F+SAU_V_SIZE<=a) ->
      disjoint_from (Cursor.operand_writes F depth) a n).
  { intros a n low sep. cbn [Cursor.operand_writes disjoint_from]. intuition lia. }
  assert (static : forall a v, a+8<=AddrAUS.img_hi -> rw_cells psegsAUS m a [C8 v] -> rw_cells psegsAUS mx a [C8 v]).
  { intros a v hi cell. eapply rw_cells_transport;[exact cell|exact writes|exact mono|].
    apply apart;cbn [cells_size csize];lia. }
  refine (conj ir (conj outr (conj img (conj floor (conj separate
     (conj (static AddrAUS.d_sc_in _ ltac:(lia) ci) (conj (static AddrAUS.d_sc_out _ ltac:(lia) co) (conj size (conj byte _))))))))).
  eapply bytes_at_transport;[exact contents|exact writes|]. unfold to_bytes;rewrite length_map.
  change (Z.of_nat (length bytes)<=8192) in size. apply apart;lia.
Qed.

Definition relation (raw:Z) (cap:N) := 0<=raw<65536 /\ 0<=Z.of_N cap<=16384 /\ Z.of_N cap=raw.

Lemma read F FB R d0 d s m c sv hw slot hn z ist pv input output bytes
  s8 t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc :
  C.ctx23 resv F FB sv -> C.st23c LR HP AI F FB R d s m c sv hw ->
  C.room23 d0 21 d -> DriverRuntimeKitA.kit m -> B.src13 d c slot hn z ist pv hw ->
  Input.buffers F m input output bytes ->
  implMDA R ((dsl_bounded DslZlib.Lz DslZlib.SC_OUT : MD PStateA aptrA zt zobj N) d) s
    (fun result sx Rx msx => let '(cap,dx):=result in
      sx=s /\ Rx=R /\ exists raw mx cx,
        relation raw cap /\ C.ret23 F FB (wz (zlength bytes)) Read.capacity_return (wz raw)
          (wz pv) (wz Guard.input_page) s8 (wz Guard.output_page) (wz SHB) (wz (V_A F)) fc mx msx /\
        C.st23c LR HP AI F FB Rx dx sx mx cx sv hw /\ C.room23 d0 21 dx /\
        DriverRuntimeKitA.kit mx /\ B.src13 dx cx slot hn z ist pv hw /\
        Input.buffers F mx input output bytes /\ presFA AI (arm_ctxA F FB) (winArmSAU F FB) m mx)
    (MS (arm_regsSAU F FB (wz 2) (wz Guard.staged) (wz (ac_gp F)) (wz RATP_A)
           t0 t1 t2 (wz (zlength bytes)) a1 a2 a3 a4 a5 a6 a7 (wz pv) (wz Guard.input_page)
           s8 (wz Guard.output_page) (wz SHB) (wz (V_A F)) t3 t4 t5 t6) fr (wz Guard.staged) fc None m (seg_rom psegsAUS)).
Proof.
  intros context state (ar & gz & mf & di) kit source buffers.
  pose proof context as (ctx & top & fake & saves & _).
  destruct state as (fp & inv & ((lo & mid & frame) & hncell) & fk).
  pose proof inv as (la & lbl & err & opened).
  assert (prog : 0<zlength (d_prog d)) by (rewrite (mf_progA _ _ _ mf);exact (proj2 ar)).
  destruct (ProgramInputA.available LR HP AI F FB R d s m c ctx top fake fp inv prog) as
    (vat & payload & mi & ready & stack & room & high & vm_sep & ptop & plen & shb & shv & shp & vr & pr & img & sr & ir & vf & vs & pf & ps & rel & wf).
  pose proof rel as (_ & _ & pc & _ & pend & _). pose proof (vw_cur _ wf) as cur.
  set (P:=to_bytes (d_prog d)) in *.
  pose proof (H_u16.u16_bounds (mv_frame_end c) P (mv_pc c) ltac:(lia)) as (ur & _).
  change (0<=H_u16.u16_val c P<65536) in ur.
  eapply (C.implMDA_run23 R _ (Bound.boundedDA 16384%N));[intros;apply Bound.dsl_bounded_evalSA|].
  destruct (Bound.bounded_simA HP (ac_pay F) (ac_cfg F) 16384%N d c rel wf) as (value & rel' & wf' & stay).
  pose proof (SA_A26_proof.boundedDA_prstep26 16384%N d) as progress.
  destruct (Bound.boundedDA 16384%N d) as [cap d'] eqn:res. cbn [fst snd] in value,rel',wf',progress |- *.
  destruct (SA_A26_proof.prstep_fields26 _ _ progress) as (arena & handles & table & blocks & program & cfg & sched & ticks & steps & _).
  change (Z.of_N cap=H_u16.u16_val c P mod 16385) in value.
  pose proof ctx as (_ & _ & depth & _). unfold ARM_STACK_A in depth. unfold SAU_DS_FRAME in top.
  pose proof (SAU_A16_sites.v_below16 F (actx_okA_site F ctx)) as vm_low. unfold SAU_V_SIZE in vm_low.
  unfold arm_regsSAU. apply Read.enter. eapply ExecF.evtF_mono.
  - eapply (BoundedReadAU.bounded_read_full R (ac_s1 F) (V_A F) 16384 c P (ac_lo F) m fr fc); first [eassumption|lia|right;unfold VSIZE;lia].
  - intros ms (ra & u11 & u12 & u13 & u14 & u15 & u16 & u17 & mx & machine & writes & wm & mi' & vat' & _).
    assert (changed : munch (Cursor.operand_writes F 48) m mx).
    { eapply munch_weaken;[|exact writes]. intros x off. cbn [Cursor.operand_writes outside] in *.
      unfold SAU_V_SIZE in off;intuition lia. }
    destruct (Cursor.operand_open LR HP AI ltac:(DriverAstrCallsAU.operation_frame) ltac:(DriverAstrCallsAU.operation_frame)
      ltac:(DriverAstrCallsAU.operation_frame) ltac:(first [DriverAstrCallsAU.operation_frame|CoreCallsAU.operation_cell])
      ltac:(first [DriverAstrCallsAU.operation_frame|CoreCallsAU.operation_cell]) F FB R d d' s m mx c _ sv lo mid 48 la lbl err
      ctx top fake saves opened frame fk ltac:(lia) vat' rel' wf' eq_refl eq_refl arena handles table blocks program cfg sched ticks steps changed wm mi')
      as (opened' & frame' & fk' & pres).
    assert (inv' : MemInvAc LR HP AI (arm_ctxA F FB) R d' s mx (set_pc c (u16_pc c P))) by (exists la,lbl,err;exact opened').
    assert (hncell' : rw_cells psegsAUS mx (ac_s1 F+112) [C8 hw]).
    { eapply rw_cells_transport;[exact hncell|exact writes|exact wm|]. cbn [cells_size csize disjoint_from].
      repeat split;first [exact I|left;lia|right;lia]. }
    pose proof (Z.mod_pos_bound (H_u16.u16_val c P) 16385 ltac:(lia)) as modrange.
    split;[reflexivity|]. split;[reflexivity|]. exists ((H_u16.u16_val c P mod 16385)),mx,(set_pc c (u16_pc c P)).
    split;[unfold relation;lia|]. split.
    + unfold C.ret23. exists ra,t0,t1,t2,u11,u12,u13,u14,u15,u16,u17,t3,t4,t5,t6,fr.
      rewrite MState.ret_pc_even in machine by (vm_compute;intuition congruence). exact machine.
    + split;[exact (conj fp (conj inv' (conj (conj (ex_intro _ lo (ex_intro _ mid frame')) hncell') fk')))|].
      split.
      * split;[exact ar|]. split;[exact gz|]. split;[|eapply ArmKit25SA.prstep_dinv;[exact progress|lia|exact di]].
        eapply (mf_transA 21 0 d0 d);[exact mf|apply ModelFrameA.prstep_mfA;[exact progress|lia]|lia|lia].
      * split;[eapply DriverDispatchA.exit_kit_keep;[exact kit|exact pres|eapply C.minvc_glob23;exact inv']|].
        split;[unfold B.src13;rewrite handles;exact source|].
        split;[eapply (preserve_buffers F FB sv m mx input output bytes 48);[exact context|exact buffers|lia|exact changed|exact wm]|exact pres].
Qed.
End ReadCapacity.
