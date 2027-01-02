(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrCallsAU DriverAstrPushArmAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import DriverAstrResetContextAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrPushArmAU PushSelectA StageCallAU DeflateParamsModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import SAU_A16_sites.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_minvA ArmFrameKitSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require AFpZoneSAU ASpPresSAU DriverRuntimeKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AFpZone ABase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Streams Require PushModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require stage_siteSA_stmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
Import ListNotations. Local Open Scope Z_scope.
Module StageSite := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.stage_siteSA_stmt.
Module Zone := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.
Module Range := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.
Module ArmFrame := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmFrameKitSA.
Module Preserve := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpPresSAU.

Section Stage.
Context {rc : runConstT}.
Variable resv : list (Z*Z).
Definition capacity_request (service:DS->N->Z->zstrm->deflate_state->list Z->Prop->Prop) :=
 forall F FB R0 d0 m0 sv slot hn z ds pv sin sout R d s m c inb
  (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s8 t3 t4 t5 t6 : word) fr fc,
  B.ctx13 resv F FB sv -> DriverRuntimeKitA.kit m0 -> Zone.fpk (ac_L F) R0 R ->
  B.st13c LR HP AI F FB R d s m c sv (wz hn) -> B.room13 d0 21 d ->
  presFA AI (arm_ctxA F FB) (winArmSAU F FB) m0 m -> B.src13 d c slot hn z ds pv (wz hn) ->
  frm0 fc -> 0 < sin < 2^64 -> 0 < sout < 2^64 ->
  rw_cells psegsAUS m AddrAUS.d_sc_in [C8 (wz sin)] -> rw_cells psegsAUS m AddrAUS.d_sc_out [C8 (wz sout)] ->
  bytes_at psegsAUS m sin (to_bytes inb) -> Forall (fun b => 0<=b<256) inb -> zlength inb <= 8192 ->
  service d slot hn z ds inb (implMDA R (PushModel.after_input resv slot hn z ds inb d) s (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrPushArmAU.returned F FB R0 d0 m0 sv)
    (MS (mkR (wz PushSelectA.staged) (wz (ac_s1 F)) (wz (ac_gp F)) (wz RATP_A)
             t0 t1 t2 (wz (ac_sp F)) (wz (ac_s1 F)) (wz (zlength inb)) a1 a2 a3 a4 a5 a6 a7
             (wz FB) (wz (shadow_of FB)) (wz FB) (wz 2) (wz pv) (wz PushSelectA.input_page) s8 (wz PushSelectA.output_page) (wz SHB) (wz (V_A F)) t3 t4 t5 t6)
        fr (wz PushSelectA.staged) fc None m (seg_rom psegsAUS))).

Definition read_capacity := capacity_request (fun _ _ _ _ _ _ goal=>goal).
Definition read_capacity_with_model := capacity_request (fun d slot hn z ds inb goal=>
  PushModel.public_result d slot hn z ds inb -> goal).

Theorem public_at_stage F FB R d0 d s m c sv slot hn z ds pv inb :
  B.st13c LR HP AI F FB R d s m c sv (wz hn) -> B.room13 d0 21 d ->
  B.src13 d c slot hn z ds pv (wz hn) -> PushModel.public_result d slot hn z ds inb.
Proof.
  intros (_ & inv & _) (_ & _ & _ & di) (_ & _ & small & _ & held & ptr).
  destruct (proj1 (MemInvAc_iff LR HP AI _ _ _ _ _ _) inv) as (la & lb & er & opened).
  destruct opened as (_ & _ & _ & _ & _ & _ & represented & _).
  assert (plain:OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LibRepFullA.librepFullA m d (pws c) la lb)
    by first [exact represented|exact (proj1 represented)].
  destruct plain as (ha & lib).
  pose proof lib as (_ & _ & _ & _ & _ & _ & _ & _ & _ & table & _).
  destruct (DeflateParamsModelA.header d m (pws c) la lb ha slot pv hn z ds lib small held ptr) as (member & facts).
  exact (PushModel.public_at_input d slot hn z ds inb di table small held member facts).
Qed.

Theorem use_model (next:read_capacity_with_model) : read_capacity.
Proof.
  intros F FB R0 d0 m0 sv slot hn z ds pv sin sout R d s m c inb
    t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s8 t3 t4 t5 t6 fr fc
    ctx kit growth state room kept source frm si so inc outc bytes byte_range size.
  apply (next F FB R0 d0 m0 sv slot hn z ds pv sin sout R d s m c inb
    t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s8 t3 t4 t5 t6 fr fc
    ctx kit growth state room kept source frm si so inc outc bytes byte_range size).
  exact (public_at_stage F FB R d0 d s m c sv slot hn z ds pv inb state room source).
Qed.

Theorem from_capacity (next : read_capacity) : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrPushArmAU.staged_path resv.
Proof.
  intros F FB R0 d0 m0 sv slot hn z ds pv sin sout R d s m c t0 t1 t2 a4 a5 a6 a7 s8 t3 t4 t5 t6 fr fc
    ctx kit grown (fp & inv & ((lo & mid & df) & hncell) & fk) room kept src frm si so inc outc.
  pose proof ctx as (ok & top & fake & len & reserve).
  pose proof room as (initial & gz & mf & di).
  destruct (proj1 (MemInvAc_iff LR HP AI _ _ _ _ _ _) inv) as (la & lb & err & opened).
  pose proof opened as (_ & _ & _ & _ & scratch & heap & _).
  destruct scratch as (_ & _ & _ & _ & l0 & p1 & p2 & p3 & p4 & a & b & a3' & a4' & j1 & j2 & j3 & layout & ci & _).
  assert (inside : In (p1,a,8208) (ac_lb (arm_ctxA F FB) ++ la ++ lb)).
  { apply in_or_app;right;apply in_or_app;left;rewrite layout;apply in_or_app;right;cbn;tauto. }
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.blkA_range AI _ _ _ _ _ _ _ _ heap inside) as (block & _ & below).
  change (Range.ablk a (a+8208)) in block. change (a+8208<=ATOP) in below.
  pose proof (Range.ablk_lin _ _ block) as (image & alow & _ & ahigh).
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_hinsPfA.rw_cells_C8_eqHA _ _ _ _ inc ci) as equal.
  apply (f_equal bv_unsigned) in equal. rewrite !MState.unsigned_lit in equal by lia.
  assert (callsite := actx_site_pushA F FB ok fake).
  assert (site := actx_okA_site F ok).
  pose proof site as (align & low & depth & ab & hi & _ & _ & _ & _ & _ & _ & _ & _ & _ & vm_image & _).
  pose proof (v_below16 F site) as vm_low.
  assert (prog : 0 < zlength (d_prog d)).
  { rewrite (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmKitPA.mf_progA _ _ _ mf). exact (proj2 initial). }
  assert (capacity : Z.of_N (StageSite.scr_capA 0) = 8192) by reflexivity.
  assert (even : MState.ret_pc (wz PushSelectA.staged) = wz PushSelectA.staged).
  { apply MState.ret_pc_even; vm_compute; intuition congruence. }
  unfold PushModel.live. eapply B.implMDA_bindD13.
  - eapply (DriverAstrCallsAU.stage (arm_ctxA F FB) R d s m c la lb err (ac_s1 F) sin 0%nat DslZlib.K_RAW fr fc
              (wz PushSelectA.staged) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 (wz (ac_sp F)) (wz (ac_s1 F))
              a4 a5 a6 a7 (wz FB) (wz (shadow_of FB)) (wz FB) (wz 2) (wz pv) (wz PushSelectA.input_page) s8 (wz PushSelectA.output_page) (wz SHB) (wz (V_A F)) t3 t4 t5 t6).
    all: first [exact callsite|exact fp|exact opened|exact di|exact prog|exact inc|left;reflexivity|
                solve [change (ac_sp (arm_ctxA F FB)) with (ac_sp F); unfold ARM_STACK_A,SAU_DS_FRAME,StageSite.STAGE_DEPTH_A in *;lia]|
                solve [clear - top align;unfold SAU_DS_FRAME in top;Z.div_mod_to_equations;lia]|lia].
  - intros inb dx sx Rx ms post. unfold StageSite.stageA_post in post. cbn [fst snd] in post.
    destruct post as (u0 & u1 & u2 & v1 & v2 & v3 & v4 & v5 & v6 & v7 & u3 & u4 & u5 & u6 & mx & cx &
                      -> & -> & larger & opx & handles & arena & dxeq & pcs & good & bound & bytes & data & mu & mono & pres).
    rewrite capacity in mu,bound. rewrite even.
    assert (g := Zone.fpk_of_le (ac_L F) _ _ larger).
    assert (fpx : fpA (arm_ctxA F FB) Rx).
    { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.AFpZoneSAU.fpA_fpk_minvc; [exact callsite|exact inv|exact g|exact fp]. }
    assert (invx : MemInvAc LR HP AI (arm_ctxA F FB) Rx dx s mx cx).
    { apply MemInvAc_iff. exists la,lb,err. exact opx. }
    assert (pres' : presFA AI (arm_ctxA F FB) (winArmSAU F FB) m mx).
    { eapply Preserve.presFA_weaken; [exact pres|]. intros x h;right;exact h. }
    assert (srcx : B.src13 dx cx slot hn z ds pv (wz hn)).
    { destruct src as (ptr & hw & small & num & object & address).
      split; [exact ptr|]. split; [exact hw|]. split; [exact small|]. split; [exact num|]. split.
      - rewrite dxeq. destruct d; exact object.
      - unfold pws. rewrite handles. exact address. }
    unfold StageSite.stageWA,StageSite.STAGE_DEPTH_A in mu.
    change (V_A (arm_ctxA F FB)) with (V_A F) in mu.
    pose proof (@ATOP_hi rc). pose proof ok as (_ & floor & _ & limit & _).
    unfold ARM_STACK_A,SAU_DS_FRAME,Range.AIMG_HI,SAU_V_SIZE in *.
    assert (dfx : dframeA F FB lo mid sv mx).
    { eapply ArmFrame.dframeA_keepSA; [exact len|exact df|exact mu|exact mono|].
      cbn [disjoint_from]; repeat split;first [exact I|left;lia|right;lia]. }
    assert (cell_keep : forall A w, (A = ac_s1 F+112 \/ A = AddrAUS.d_sc_in \/ A = AddrAUS.d_sc_out) ->
      rw_cells psegsAUS m A [C8 w] -> rw_cells psegsAUS mx A [C8 w]).
    { intros A w location old. eapply rw_cells_transport; [exact old|exact mu|exact mono|].
      lazymatch goal with |- disjoint_from ?writes A _ => change (disjoint_from writes A 8) end. destruct location as [-> | [-> | ->]];
        cbn [disjoint_from]; repeat split; first [exact I|left;lia|right;lia]. }
    eapply (next F FB R0 d0 m0 sv slot hn z ds pv sin sout Rx dx s mx cx inb).
    + exact ctx.
    + exact kit.
    + exact (Zone.fpk_trans _ _ _ _ grown g).
    + split; [exact fpx|]. split; [exact invx|]. split.
      * split; [exists lo,mid;exact dfx|apply cell_keep;[left;reflexivity|exact hncell]].
      * eapply dfk_pres16;[exact ok|exact heap|exact pres|exact fk].
    + split;[exact initial|]. split;[exact gz|]. split;[rewrite dxeq;eapply mf_stage16;eassumption|exact good].
    + exact (B.presFA_trans13 AI _ _ _ _ _ kept pres').
    + exact srcx.
    + exact frm.
    + exact si.
    + exact so.
    + apply cell_keep;[right;left;reflexivity|exact inc].
    + apply cell_keep;[right;right;reflexivity|exact outc].
    + exact data.
    + exact bytes.
    + exact bound.
Qed.
End Stage.
