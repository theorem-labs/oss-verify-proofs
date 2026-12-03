(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import DriverAstrResetContextAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrCallsAU CoreCallsAU DriverAstrDeflateParamsFinishAU
  DriverAstrDeflateParamsPendingAU DriverAstrDeflateParamsScopeAU DriverAstrDeflateParamsCursorAccessAU DriverAstrPrimeCalleeFrameAU
  DriverAstrDeflateParamsAU DeflatePrimeBodyA DeflateParamsStreamA DeflateParamsSlotAU DeflateNewMessageA StreamMessageDataA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ArmFrameKitSA A_hinsPfA A_nsiteS AFpZoneSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sites Require note_msg_siteSA note_msg_siteSA_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require GlobRelroHeapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require SA_A05_proof_3 ModelFrameA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require U_vnote.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsGen ZArmsD.
Import ListNotations. Local Open Scope Z_scope.
Module Q:=DeflatePrimeBodyA.
Module Gen:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.
Module S:=DriverAstrDeflateParamsScopeAU.
Module P:=DriverAstrDeflateParamsPendingAU.
Module Frame:=DriverAstrPrimeCalleeFrameAU.
Module Finish:=DriverAstrDeflateParamsFinishAU.
Module Msg:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sites.note_msg_siteSA.
Module Note:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_nsiteS.

Local Lemma message_call {rc:runConstT}: Msg.note_msg_siteSA_stmt LR HP AI.
Proof.
  apply note_msg_siteSA_proof.note_msg_siteSA_proof;
    first [solve [DriverAstrCallsAU.operation_frame]|solve [CoreCallsAU.note_laws]|CoreCallsAU.operation_cell|exact DriverAstrCallsAU.report|
      exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.GlobRelroHeapA.rtsl_heapA AI)].
Qed.

Section Message.
Context {rc:runConstT} (resv:list (Z*Z)).
Theorem finish F FB R0 d0 m0 R d s m c sv hw p q slot z ds n pv rv cap k
    t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc :
  Q.ctx09 resv F FB sv -> S.frame F FB R d s m c sv hw p q ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk (ac_L F) R0 R ->
  presFA AI (arm_ctxA F FB) (winArmSAU F FB) m0 m -> Q.room09 d0 k d -> 0<=k<=60 ->
  DeflateParamsSlotAU.held04 d slot z ds n -> nthN slot (pws c) 0=pv -> -2^31<=rv<2^31 -> frm0 fc ->
  rw_cells psegsAUS m (ac_s1 F+56) [C8 (wz (Z.shiftr (pv+24) 3+SHB))] -> rw_cells psegsAUS m (ac_s1 F+64) [C8 (wz (pv+24))] ->
  implMDA R (bindD (Gen.note_msg psa_so set_so_psa z) (fun _=>retD (ZArmsD.rc_okZ rv)) d) s
    (DriverAstrDeflateParamsAU.returned F FB R0 d0 m0 sv)
    (MS (arm_regsSAU F FB (wz (V_A F)) (wz Finish.message_return) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 (wz (V_A F)) (wz pv)
      a2 a3 a4 a5 a6 a7 (wz pv) (wz (pv+32)) (wz (FB+416)) (wz rv) (wz cap) (wz (Z.shiftr (pv+32) 3+SHB)) t3 t4 t5 t6)
      fr (wz AddrAUS.f_note_msg) fc None m (seg_rom psegsAUS)).
Proof.
  intros ctx scope grow pf room kb held ptr range f0 c56 c64.
  pose proof ctx as (ok & top & fake & len & reserved). pose proof scope as (fp & inv & _ & rest & (gap & xp & pad & xq) & sh).
  destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmFrameKitSA.arm_site_ofSA F FB ok fake) as (site & free0 & free3 & _).
  pose proof ok as (aligned & floor & depth & hi & _). unfold SAU_DS_FRAME in top. unfold ARM_STACK_A in depth.
  pose proof (@ATOP_hi rc) as top0. unfold ATOP_MAX in top0.
  destruct (DeflateParamsStreamA.stream (arm_ctxA F FB) R d s m c slot z ds n pv
    (proj1 (proj1 (DriverAstrRepAU.cells _ _ _ _ _ _) inv)) (proj1 held) (proj2 held) ptr)
    as (la & lb & err & ha & bp & a & size & opened & _ & rep & member & base & span & (band & low & upper & align) & dr & sr & zeros).
  destruct rep as (ds' & eqd & (st & pp & gh & zs & _) & _).
  destruct zs as (_ & _ & _ & _ & _ & _ & _ & _ & (ma & msg & field) & _).
  pose proof (B.minvc_meminv13 LR HP AI _ _ _ _ _ _ inv) as mi.
  assert (gs:glob_shzSAU m) by (unfold DeflateParamsStreamA.Memory.MemInvAo in opened;tauto).
  destruct (StreamMessageDataA.deflate m _ ma mi (proj1 gs) msg) as (null & string).
  pose proof (DeflateParamsStreamA.Base.ablk_lin _ _ band) as (img & alow & atop & under).
  assert (shadow:u8ro psegsAUS m (shadow_of(pv+48)) [Z_to_bv 8 0]).
  { replace (pv+48) with (a+64) by lia. apply (DriverAstrDeflateParamsCursorAccessAU.field_shadow m a size 64 zeros align);lia. }
  assert (data:rng R (pv+48) 8) by (eapply ExecF.rng_sub;[exact dr|lia|lia]).
  assert (shade:rng R (shadow_of(pv+48)) 1).
  { eapply ExecF.rng_sub;[exact sr| |];unfold shadow_of,AsanEmbed.shad,AsanEmbed.shlen,AsanEmbed.ASHOFF,SHB;
     rewrite !Z.shiftr_div_pow2 by lia;change (2^3) with 8;Z.div_mod_to_equations;lia. }
  pose proof room as (entry & gz & mf & di). pose proof (ArmKitPA.mf_out_bytesA _ _ _ mf) as ob.
  pose proof entry as ((_ & _ & ob0) & _);unfold ARM_OUT_MAX,ARM_NOTES_MAX in ob0.
  assert (bytes:d_out_bytes d+239<2^63) by lia.
  unfold arm_regsSAU. eapply B.implMDA_bindD13.
  - eapply (message_call (arm_ctxA F FB) R d s m c z pv (ma mod 2^64) (ac_s1 F));
      first [exact site|exact fp|exact inv|exact free0|exact free3|exact shadow|exact data|exact shade|exact null|exact string|exact bytes|exact f0|
        solve [rewrite Z_to_bv_mod64;exact field]|solve [change ((pv+48) mod 8=0);Z.div_mod_to_equations;lia]|
        solve [left;change (pv+48+8<=ac_lo F);lia]|solve [change (pv+48+8<=2^47);lia]|
        solve [change (ac_sp F-ARM_STACK_A+Note.NOTE_STACK_A<=ac_s1 F);unfold ARM_STACK_A,Note.NOTE_STACK_A;lia]|
        solve [change (ac_s1 F<=ac_sp F-32);lia]|solve [Z.div_mod_to_equations;lia]].
  - intros u dx sx Rx last (grown & post).
    destruct post as (y5 & y6 & y7 & y10 & y11 & y12 & y13 & y14 & y15 & y16 & y17 & y28 & y29 & y30 & y31 & fr' & fx & mx & machine
      & f0' & updated & inv' & kept & mu & wm & same).
    cbn [snd] in updated. set (line:=Msg.nm_lineSA z) in *. set (cx:=U_vnote.vnote_vmc 1 c line (U_vnote.vnote_emitted c (zlength line))) in *.
    assert (fp':fpA (arm_ctxA F FB) Rx) by (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.AFpZoneSAU.fpA_fpk_minvc;[exact site|exact inv|exact grown|exact fp]).
    pose proof (Frame.disjoint_vm resv F FB R d s m c sv ctx inv) as apart.
    assert (clear:forall a,FB<=a<FB+1024 -> ~winVA (arm_ctxA F FB) a) by
      (intros j bound;change (~(V_A F<=j<V_A F+SAU_V_SIZE));lia).
    assert (new:S.frame F FB Rx dx sx mx cx sv hw p q).
    { eapply (P.after resv);[exact ctx|exact scope|exact fp'|exact inv'|exact kept| |exact same| |].
      - intros j bj hit;contradiction (clear j bj).
      - eapply Frame.fake_cells;[lia|cbn;lia|exact xp|exact kept|]. cbn;intros j bj;apply clear;lia.
      - eapply Frame.fake_cells;[lia|cbn;lia|exact xq|exact kept|]. cbn;intros j bj;apply clear;lia. }
    assert (budget:Q.room09 d0 (k+1) dx).
    { rewrite updated. pose proof (DeflateNewMessageA.length_bound z) as ll. fold line in ll.
      split;[exact entry|]. split;[exact gz|]. split.
      - eapply (ArmKitPA.mf_transA k 1 _ d);[exact mf| |lia|lia].
        apply SA_A05_proof_3.tune_mf_note05;[exact ll|exact (ModelFrameA.mf_pcfeA _ _ _ mf)].
      - apply ModelFrameA.vnote_dA_dinvA;[exact ll|exact bytes|exact di]. }
    assert (selected:DeflateParamsSlotAU.held04 dx slot z ds n).
    { rewrite updated. unfold Note.vnote_dA. cbv zeta. repeat match goal with |- context [if ?b then _ else _]=>destruct b end;exact held. }
    assert (words:forall off v,0<=off -> rw_cells psegsAUS m (ac_s1 F+off) [C8 v] -> rw_cells psegsAUS mx (ac_s1 F+off) [C8 v]).
    { intros off v lo cell. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_hinsPfA.rw_cells_agreeA;[exact cell|].
      pose proof (rw_cells_bound _ _ _ _ cell). intros j inside;apply same;lia. }
    apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplAKit.implMDA_ret.
    eapply (Finish.finish resv F FB R0 d0 m0 Rx dx sx mx cx sv hw p q slot z ds n pv rv cap y10 fx last (k+1));
      first [exact ctx|exact new|exact budget|exact selected|exact ptr|exact range|exact f0'|solve [eapply words;[lia|eassumption]]|lia|idtac].
    + eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk_trans;eassumption.
    + eapply B.presFA_trans13;[exact pf|].
      eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmFrameKitSA.presFA_weakenSA;[|exact kept];intros j hj;right;exact hj.
    + unfold Q.ret09. rewrite machine,MState.ret_pc_even by (vm_compute;intuition congruence). do 16 eexists;reflexivity.
Qed.
End Message.
