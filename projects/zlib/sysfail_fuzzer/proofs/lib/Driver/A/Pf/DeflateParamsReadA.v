(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import DeflateResetContextA SA_A04_walk SA_A04_walk3.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require DeflateParamsBodyA DeflateParamsOpenA DeflateParamsFrameA
  DeflateParamsStreamA DeflatePrimeReadsA SA_A05_proof_2 CoreCallsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import ASpKitSA A_minvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require ProgramInputA LocalCursorA A_u16f A_zsiteSA ArmFrameKitSA ArmHsetSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import BlkDef.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import H_u16.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ArmStmtSA.
Import ListNotations. Local Open Scope Z_scope.
Module Q := DeflateParamsBodyA.
Module M := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_minvA.
Section Read.
Context {rc:runConstT}.
Variable resv:list(Z*Z).
#[local] Abbreviation OPA04 := DeflateParamsOpenA.enabled.
#[local] Abbreviation ctx04 := (Q.ctx04 resv).
#[local] Abbreviation room04 := Q.room04.
#[local] Abbreviation u16_post04 := (Q.u16_post04 AI OPA04).
Theorem read : forall (F : actxA) (FB : Z) (RNG : footprint) (d0 d : DS) (s : PStateA) (m : mem) (sv : list word)
      (hw : word) (slot : N) (pv so : Z) (w40 w48 w56 w80 rcw : word) (k : Z)
      (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (FR : bvmap 5 word) (fc : bv 32),
    ctx04 F FB sv -> OPA04 F FB RNG d s m sv hw slot pv so w40 w48 w56 w80 -> room04 d0 k d -> dblk d -> frm0 fc ->
    implMDA RNG (dsl_u16 d) s
      (fun r s' RNG' ms' => u16_post04 F FB RNG d0 d m sv hw slot pv so w40 w48 w56 w80 rcw s6 s7 s8 s9 s10 s11 k
                              (fst r) (snd r) s' RNG' ms')
      (MS (arm_regsSA F FB rcw (wz SA4_RET_U16) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 (wz (V_A F)) a1 a2 a3 a4 a5 a6 a7
             s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          FR (wz AddrAS.f_dsl_u16) fc None m (seg_rom psegsAS)).

Proof.
  intros F FB R d0 d s m sv hw slot pv so w40 w48 w56 w80 rcw k t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 fr fc
    ctx (c & z & ds & n & old & (small & held) & ptr & sop & sco & ci & co & saved) room blk f0.
  pose proof ctx as (ok & top & fake & len & reserve). pose proof old as (fp & inv & ((lo & mid & df) & hn) & _).
  pose proof room as ((_ & pos) & _ & mf & di).
  assert (live:0<zlength (d_prog d)) by (rewrite (ArmKitPA.mf_progA _ _ _ mf);exact pos).
  destruct (ProgramInputA.available LR HP AI F FB R d s m c ok top fake fp inv live) as
    (vat & data & mi & pre & stack & depth & high & apart & endp & plen & bound & shadow & psh & vr & pr & vi & sr & ir & vf & vs & pf & ps & rel & wf).
  set (prog:=to_bytes (d_prog d)) in *.
  destruct (SA_A05_proof_2.cursor16_model05 HP _ _ d c rel wf) as (model & bounds & value).
  fold prog in model,bounds,value. apply (B.implMDA_run13 R _ A_vop_libA.u16DSA);[exact (A_vop_libA.dsl_u16_evalSA d)|].
  rewrite model. cbn [fst snd]. unfold arm_regsSA.
  eapply ExecF.evtF_cut.
  { eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_u16f.dsl_u16_specA R (ac_s1 F) (V_A F) c prog (ac_lo F));assumption. }
  intros ms (r1 & r11 & r12 & r13 & r14 & r15 & r16 & r17 & m' & -> & mu & wm & mi' & vat' & rest).
  rewrite (MState.ret_pc_even SA4_RET_U16) by (vm_compute;intuition congruence).
  set (pc:=u16_pc c prog) in *.
  destruct (DeflateParamsStreamA.stream (arm_ctxA F FB) R d s m c slot z ds n pv inv small held ptr)
    as (la & lb & er & ha & p & a & sz & opened & _ & _ & member & base & bytes & (band & _ & under & _) & _).
  pose proof opened as (_ & _ & _ & _ & _ & heap & _).
  pose proof (proj1 (ArmFrameKitSA.arm_site_ofSA F FB ok fake)) as site.
  assert (within:In (p,a,sz) (ac_lb (arm_ctxA F FB) ++ la ++ lb)) by (apply in_or_app;right;apply in_or_app;left;exact member).
  pose proof (M.V_apart_blk AI (arm_ctxA F FB) FB R s la lb m heap site (p,a,sz) within) as separation.
  change (a+sz<=V_A F \/ V_A F+SA_V_SIZE<=a) in separation.
  pose proof (DeflateParamsStreamA.Base.ablk_lin _ _ band) as (after_image & _ & _).
  unfold DeflateParamsStreamA.Base.AIMG_HI in after_image.
  pose proof ok as (_ & floor & room_stack & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & image_vm & _).
  unfold SA_DS_FRAME in top. unfold ARM_STACK_A in room_stack.
  assert (vm_top:V_A F+SA_V_SIZE<=ATOP).
  { change (V_A (arm_ctxA F FB)+SA_V_SIZE<=ATOP). eapply A_zsiteSA.zV_topSA;[exact site|exact heap]. }
  assert (wide:munch (LocalCursorA.operand_writes F 16) m m').
  { eapply munch_weaken;[|exact mu]. intros x H. cbn [LocalCursorA.operand_writes outside] in *. unfold SA_V_SIZE in H. intuition lia. }
  destruct (LocalCursorA.operand_state LR HP AI ltac:(CoreCallsA.operation_frame) ltac:(CoreCallsA.operation_frame)
     ltac:(CoreCallsA.operation_frame) ltac:(CoreCallsA.operation_frame) ltac:(CoreCallsA.operation_frame)
     F FB R d (sd_pc d pc) s m m' c (set_pc c pc) sv lo mid 16 la lb er ok top fake len opened df ltac:(lia) vat')
     as (opened' & _ & _ & _ & kept);
    [vm_rel_fromA rel|destruct wf;constructor;dvcbnA;try assumption;lia|reflexivity ..|exact wide|exact wm|exact mi'|].
  assert (closed':MemInvAc LR HP AI (arm_ctxA F FB) R (sd_pc d pc) s m' (set_pc c pc)) by
    (apply M.MemInvAc_iff;now exists la,lb,er).
  assert (same:forall x,ac_s1 F<=x<2^64 -> m' (Mem.wa x)=m (Mem.wa x)).
  { intros x H. apply mu. rewrite Mem.wa_unsigned by (pose proof (@ATOP_lo rc);unfold ATOP_MIN in *;lia).
    cbn [outside]. unfold SA_V_SIZE in vm_top. intuition lia. }
  pose proof (DeflateParamsFrameA.vm_after resv _ F FB R R d (sd_pc d pc) s s m m' c (set_pc c pc) sv hw (wz 0) (wz 0)
     ctx old fp closed' kept same) as next.
  apply ExecF.evtF_done. split;[apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFpZone.fpk_refl|].
  exists fc,m'. split;[unfold Q.ret04;do 16 eexists;reflexivity|]. split;[exact f0|]. split;[exact value|]. split.
  - exists (set_pc c pc),z,ds,n. split;[exact next|]. split;[exact (conj small held)|]. split;[exact ptr|]. split;[exact sop|].
    assert (sco_bound:SA4_SCOUT+8<=AddrAS.img_hi) by (vm_compute;easy).
    pose proof (@ATOP_lo rc). unfold ATOP_MIN in *. unfold SA_V_SIZE in separation,vm_top.
    split;[eapply rw_cells_transport;[exact sco|exact mu|exact wm|cbn [disjoint_from cells_size csize];repeat split;try exact I;lia]|].
    split;[eapply rw_cells_transport;[exact ci|exact mu|exact wm|cbn [disjoint_from cells_size csize];repeat split;try exact I;lia]|].
    split;[eapply rw_cells_transport;[exact co|exact mu|exact wm|cbn [disjoint_from cells_size csize];repeat split;try exact I;lia]|].
    eapply rw_cells_transport;[exact saved|exact mu|exact wm|cbn [DeflateParamsOpenA.saved disjoint_from cells_size csize];repeat split;try exact I;lia].
  - split;[apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ArmHsetSA.presFA_winArmHS;exact kept|].
    split;[exact (DeflatePrimeReadsA.room_pc _ _ _ _ room bounds wf)|].
    exact (conj blk (conj eq_refl eq_refl)).
Qed.
End Read.
