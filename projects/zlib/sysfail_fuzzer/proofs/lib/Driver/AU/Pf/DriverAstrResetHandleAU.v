(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrResetSlotAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrCallsAU DriverAstrRepAU DriverAstrStreamLawsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import DriverAstrResetContextAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DeflateResetSlotA FoundHandleAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sites Require dsl_hset_specA_r2 dsl_hset_specA_r2_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ProgramInputA ArmFrameKitSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
Import ListNotations. Local Open Scope Z_scope.
Section Reset.
Context {rc:runConstT}.
Variable resv:list(Z*Z).
Theorem call F FB R d0 d s m c sv hw slot n z ds pv rv ad s7 s8 s9
    t0 t1 t2 a5 a6 a7 t3 t4 t5 t6 fr fc :
  B.ctx13 resv F FB sv -> B.st13c LR HP AI F FB R (B.hs13 d slot z ds n) s m c sv hw ->
  B.src13 (B.hs13 d slot z ds n) c slot n z ds pv hw ->
  B.room13 d0 21 (B.hs13 d slot z ds n) -> B.adl13 R m pv ad ->
  (ds_status ds=INIT_STATE \/ ds_status ds=GZIP_STATE) ->
  evtFA psegsAUS R
    (fun ms' => exists m' a0,
      B.ret13 F FB (wz pv) SA13_JOIN a0 (wz rv) s7 s8 s9 (wz SHB) (wz (V_A F)) fc m' ms' /\
      B.st13 LR HP AI F FB R (B.hs13 d slot z ds (Z.land n (-257))) s m' sv hw /\
      presFA AI (arm_ctxA F FB) (winArmSAU F FB) m m' /\
      B.room13 d0 21 (B.hs13 d slot z ds (Z.land n (-257))) /\ B.adl13 R m' pv ad)
    (MS (arm_regsSAU F FB (wz pv) (wz SA13_RET_SET) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2
       (wz (V_A F)) (wz 3) (wz pv) (wz pv) (wz (Z.land n (-257))) a5 a6 a7
       (wz rv) s7 s8 s9 (wz SHB) (wz (V_A F)) t3 t4 t5 t6)
     fr (wz AddrAUS.f_dsl_hset) fc None m (seg_rom psegsAUS)).
Proof.
  intros ctx state src room adler ok. pose proof (DriverAstrResetSlotAU.clear resv F FB R d0 d s m c sv hw slot n z ds pv ctx state src room)
    as (i & vat & wf & vsh & mi & v0 & hi & found & close).
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ASegKitA.hset_findA_some _ _ _ _ _ found) as (il & ih & num & present).
  pose proof ctx as (site & frame & fake & len & reserved). pose proof state as (fp & inv & _).
  pose proof room as ((_ & prog0) & gz & mf & di). pose proof (ArmKitPA.mf_progA _ _ _ mf) as prog.
  set (old:=B.hs13 d slot z ds n) in *. assert (live:0<zlength (d_prog old)) by (rewrite prog;exact prog0).
  destruct (ProgramInputA.available LR HP AI F FB R old s m c site frame fake fp inv live)
    as (_ & _ & _ & _ & stack & depth & top & apart & _ & _ & shadow & _ & _ & valid & _ & img & stkfp & imgfp & vfp & sfp & _).
  pose proof (B.hn_num13 resv F FB sv ctx) as limits. pose proof site as (_ & _ & _ & _ & _ & align & _).
  assert (v8:V_A F mod 8=0) by (unfold V_A,SAU_V_OFF; Z.div_mod_to_equations;lia).
  pose proof src as (ptr & _ & _ & nr & _). pose proof (B.land_m257_range13 _ nr) as cleared.
  unfold arm_regsSAU; eapply ExecF.evtF_mono.
  { eapply (dsl_hset_specA_r2_proof.dsl_hset_specA_r2_proof R (ac_s1 F) (V_A F) c 3 pv pv (Z.land n (-257)) (ac_lo F) m fr fc);
      [exact vat|exact wf|exact v8|lia|unfold VSIZE;lia|lia|lia|unfold zu64;lia|exact cleared|exact mi|exact stack|exact depth|exact top|exact apart
       |exact shadow|exact vsh|exact valid|exact img|exact stkfp|exact imgfp|exact vfp|exact sfp]. }
  intros ms (y1 & y5 & y6 & y7 & y10 & y11 & y15 & y16 & y17 & y28 & y29 & m' & -> & mu & wm & mi' & vat' & _).
  assert (where_: Z.of_N (Z.to_N i)=i) by lia.
  pose proof (FoundHandleAU.selected c (Z.to_N i) pv (Z.land n (-257)) ltac:(now rewrite where_)) as upd.
  rewrite where_ in upd. rewrite upd in vat'.
  destruct (close ok num m' present mu wm mi' vat') as (state' & pr & room' & kept).
  exists m',y10. split.
  { unfold B.ret13. rewrite (MState.ret_pc_even SA13_RET_SET) by (vm_compute;intuition congruence).
    exists y1,y5,y6,y7,y11,(wz pv),(wz pv),(wz (Z.land n (-257))),y15,y16,y17,y28,y29,t5,t6,fr. reflexivity. }
  exact (conj state' (conj pr (conj room' (kept ad adler)))).
Qed.
End Reset.
