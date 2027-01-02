(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require PushSelectA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrCallsAU DriverAstrPushCapacityAU DriverAstrPushSpillAU.


From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import DriverAstrResetContextAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrPushCapacityAU CoreCallsAU SAU_A16_sites.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sites Require dsl_u8_specA_r2_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrPushSpillAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ProgramInputA DriverRuntimeKitA DriverDispatchA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require SA_A29_proof SA_A28_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver Require InputByteModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import U_u8.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmKitPA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require MState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
Import ListNotations.
Open Scope Z_scope.
Module Capacity := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrPushCapacityAU.
Module Input := Capacity.Input.
Module C := Input.C.
Module Guard := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.PushSelectA.
Module Cursor := Capacity.Cursor.
Section Flush.
Context {rc:runConstT}.
Variables (resv:list (Z*Z)) (F:actxA) (FB:Z) (R:footprint) (d0 d:DS) (s:PStateA)
  (sv:list word) (hw:word) (slot:N) (hn:Z) (z:zstrm) (ist:deflate_state) (pv input output:Z)
  (bytes:list Z) (raw:Z) (cap:N) (s8:word) (fc:bv 32).

Definition spills (m:mem) := rw_cells psegsAUS m (ac_s1 F+80) [C8 (wz (Z.of_N cap))] /\ rw_cells psegsAUS m (ac_s1 F+88) [C8 (wz (V_A F))].
Definition ready (fl:N) (dc:DS) (m:mem) (ms:machine_state) :=
  exists b, 0<=b<256 /\ Z.of_N fl=b mod 7 /\
    exists (ra t0 t1 t2 y1 y2 y3 y4 y5 y6 y7 t3 t4 t5 t6 : word) fr,
    ms=MS (arm_regsSAU F FB (wz (zlength bytes)) ra (wz (ac_gp F)) (wz RATP_A)
       t0 t1 t2 (wz b) y1 y2 y3 y4 y5 y6 y7 (wz pv) (wz Guard.input_page)
       s8 (wz Guard.output_page) (wz SHB) (wz (V_A F)) t3 t4 t5 t6) fr (wz (addr! (AddrAUS.f_dsl_step+0x1e4c))) fc None m (seg_rom psegsAUS).

Definition complete m (fl:N) (dc:DS) (ss:PStateA) (rr:footprint) ms :=
  ss=s /\ rr=R /\ exists mx cx, ready fl dc mx ms /\ spills mx /\ C.st23c LR HP AI F FB R dc s mx cx sv hw /\
  C.room23 d0 21 dc /\ B.src13 dc cx slot hn z ist pv hw /\ Input.buffers F mx input output bytes /\
  presFA AI (arm_ctxA F FB) (winArmSAU F FB) m mx /\ DriverRuntimeKitA.kit mx.

Local Lemma at_reader m initial c  t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr :
  C.ctx23 resv F FB sv -> C.st23c LR HP AI F FB R d s m c sv hw -> C.room23 d0 21 d ->
  B.src13 d c slot hn z ist pv hw -> Input.buffers F m input output bytes -> DriverRuntimeKitA.kit m ->
  presFA AI (arm_ctxA F FB) (winArmSAU F FB) initial m -> spills m ->
  implMDA R (dsl_choice 7 d) s (fun r => complete initial (fst r) (snd r))
   (MS (arm_regsSAU F FB (wz (zlength bytes)) (wz OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrPushSpillAU.flush_return) (wz (ac_gp F)) (wz RATP_A)
       t0 t1 t2 (wz (V_A F)) a1 a2 a3 a4 a5 a6 a7 (wz pv) (wz Guard.input_page)
       s8 (wz Guard.output_page) (wz SHB) (wz (V_A F)) t3 t4 t5 t6) fr (wz AddrAUS.f_dsl_u8) fc None m (seg_rom psegsAUS)).
Proof.
  intros ctx state (ar & gz & mf & di) src buffers kit before saved.
  pose proof ctx as (ok & top & block & len & _). pose proof state as (fp & inv & ((lo & mid & frame) & handle) & fake).
  assert (prog : 0<zlength (d_prog d)) by (rewrite (mf_progA _ _ _ mf);exact (proj2 ar)).
  destruct (ProgramInputA.available LR HP AI F FB R d s m c ok top block fp inv prog) as
    (vat & payload & mi & pre & stack & depth & high & vm_sep & ptop & plen & shb & shv & shp & vr & pr & img & sr & ir & vf & vs & pf & ps & rel & wf).
  set (P:=to_bytes (d_prog d)) in *. set (b:=u8_val c P). set (pc:=u8_pc c).
  assert (range : 0<=b<256) by apply u8_val_range.
  pose proof rel as (_ & _ & rpc & _ & rfe & _). pose proof (vw_cur _ wf) as position.
  assert (pc_ok : d_pc d<=pc<=d_fe d) by (pose proof (SA_A29_proof.choice_pc29A d c rpc rfe wf);unfold pc;lia).
  pose proof (SAU_A16_sites.v_below16 F (actx_okA_site F ok)) as vm_low. unfold SAU_V_SIZE in vm_low.
  pose proof ok as (_ & floor & stack_room & _). unfold ARM_STACK_A in stack_room. unfold SAU_DS_FRAME in top.
  assert (restore : forall mx, munch (Cursor.writes F 16) m mx -> wmono psegsAUS m mx -> mem_inv psegsAUS mx ->
    VAT psegsAUS mx (V_A F) (set_pc c pc) ->
    C.st23c LR HP AI F FB R (sd_pc d pc) s mx (set_pc c pc) sv hw /\ Input.buffers F mx input output bytes /\
    presFA AI (arm_ctxA F FB) (winArmSAU F FB) initial mx /\ DriverRuntimeKitA.kit mx /\ spills mx).
  { intros mx writes wm mi' vat'.
    destruct (Cursor.advance LR HP AI ltac:(DriverAstrCallsAU.operation_frame) ltac:(DriverAstrCallsAU.operation_frame)
      ltac:(DriverAstrCallsAU.operation_frame) ltac:(first [DriverAstrCallsAU.operation_frame|CoreCallsAU.operation_cell])
      ltac:(first [DriverAstrCallsAU.operation_frame|CoreCallsAU.operation_cell]) F FB R d s m mx c sv lo mid pc 16
      ok top block len inv frame fake ltac:(lia) pc_ok vat' writes wm mi') as (inv' & frame' & fake' & keep).
    assert (cell : forall off v, 0<=off -> rw_cells psegsAUS m (ac_s1 F+off) [C8 v] ->
        rw_cells psegsAUS mx (ac_s1 F+off) [C8 v]).
    { intros off v pos old. eapply rw_cells_transport;[exact old|exact writes|exact wm|].
      cbn [Cursor.writes cells_size csize disjoint_from];repeat split;first [exact I|right;lia|left;lia]. }
    split;[exact (conj fp (conj inv' (conj (conj (ex_intro _ lo (ex_intro _ mid frame')) (cell 112 _ ltac:(lia) handle)) fake')))|].
    split.
    - eapply (Capacity.preserve_buffers resv F FB sv m mx input output bytes 16);[exact ctx|exact buffers|lia| |exact wm].
      eapply munch_weaken;[|exact writes]. intros x out. cbn [Cursor.writes Cursor.operand_writes outside] in *.
      unfold SAU_V_SIZE in *. intuition lia.
    - split;[eapply C.presFA_trans23;[exact before|exact keep]|]. split.
      + eapply DriverDispatchA.exit_kit_keep;[exact kit|exact keep|eapply C.minvc_glob23;exact inv'].
      + unfold spills in *. first [exact I | destruct saved as [s0 s1];split;apply cell;[lia|exact s0|lia|exact s1]]. }
  assert (room : C.room23 d0 21 (sd_pc d pc)).
  { split;[exact ar|]. split;[exact gz|]. split.
    - eapply (mf_transA 21 0 d0 d);[exact mf|apply SA_A29_proof.mf_sd_pc29;lia|lia|lia].
    - apply SA_A28_proof.dinv_sd_pc28A;[exact di|lia]. }
  assert (src' : B.src13 (sd_pc d pc) (set_pc c pc) slot hn z ist pv hw) by exact src.
  assert (fl : Z.of_N (Z.to_N b mod 7)=b mod 7) by (rewrite N2Z.inj_mod,Z2N.id by lia;reflexivity).
  eapply (C.implMDA_run23 R _ (fun _ => ((Z.to_N b mod 7)%N,sd_pc d pc))).
  { intros st. apply (InputByteModel.choice_model HP 7 _ c (ac_pay F) (ac_cfg F));[exact rel|exact wf|discriminate]. }
  unfold arm_regsSAU. eapply ExecF.evtF_mono.
  { eapply (dsl_u8_specA_r2_proof.dsl_u8_specA_r2_proof R (ac_s1 F) (V_A F) c P (ac_lo F) m);eassumption. }
  intros ms (link & y1 & y2 & y3 & y4 & y5 & mx & machine & mu & wm & mi' & vat' & _).
    rewrite MState.ret_pc_even in machine by (vm_compute;intuition congruence).
    destruct (restore mx mu wm mi' vat') as (state' & buffers' & kept & kit' & saved').
  unfold complete. split;[reflexivity|]. split;[reflexivity|]. exists mx,(set_pc c pc).
  split.
  - exists b. split;[exact range|]. split;[exact fl|]. exists link,t0,t1,t2,y1,y2,y3,y4,y5,a6,a7,t3,t4,t5,t6,fr. exact machine.
  - exact (conj saved' (conj state' (conj room (conj src' (conj buffers' (conj kept kit')))))).
Qed.

Theorem read m c ms :
  C.ctx23 resv F FB sv -> C.st23c LR HP AI F FB R d s m c sv hw -> C.room23 d0 21 d ->
  B.src13 d c slot hn z ist pv hw -> Input.buffers F m input output bytes -> DriverRuntimeKitA.kit m ->
  Capacity.relation raw cap ->
  C.ret23 F FB (wz (zlength bytes)) Capacity.Read.capacity_return (wz raw) (wz pv) (wz Guard.input_page)
    s8 (wz Guard.output_page) (wz SHB) (wz (V_A F)) fc m ms ->
  implMDA R (dsl_choice 7 d) s (fun r => complete m (fst r) (snd r)) ms.
Proof.
  intros ctx state room src buffers kit cap_ok
    (ra & t0 & t1 & t2 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & fr & ->).
  apply C.implMDA_prefix23. eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrPushSpillAU.enter resv F FB R d s c sv hw input output bytes);
    [exact ctx|exact state|exact buffers|].
  intros mx state' buffers' kept saved vm. apply ExecF.evtF_done.
  eapply at_reader;[exact ctx|exact state'|exact room|exact src|exact buffers'| |exact kept|].
  - eapply DriverDispatchA.exit_kit_keep;[exact kit|exact kept|eapply C.minvc_glob23;exact (proj1 (proj2 state'))].
  - unfold spills. destruct cap_ok as (_ & _ & eq). rewrite eq. exact (conj saved vm).
Qed.
End Flush.
