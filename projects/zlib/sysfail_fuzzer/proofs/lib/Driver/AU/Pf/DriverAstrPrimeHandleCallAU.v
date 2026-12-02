(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrPrimeClearAU DriverAstrPrimeScopeAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrCallsAU DriverAstrRepAU DriverAstrStreamLawsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import DriverAstrResetContextAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrPrimeClearAU DriverAstrPrimeScopeAU PrimeSlotA PrimeWalkAU DeflatePrimeBodyA FoundHandleAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sites Require dsl_hset_specA_r2 dsl_hset_specA_r2_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ProgramInputA ArmFrameKitSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
Import ListNotations. Local Open Scope Z_scope.
Module Q:=DeflatePrimeBodyA.
Section Reset.
Context {rc:runConstT}.
Variable resv:list(Z*Z).
Theorem call F FB R d0 d s m c sv hw p q slot n z ds pv a5 a6 a7 s6 s7 s8 s9 s10
    t0 t1 t2 t3 t4 t5 t6 fr fc :
  Q.ctx09 resv F FB sv -> DriverAstrPrimeScopeAU.frame F FB R (Q.hs09 d slot z ds n) s m c sv hw p q ->
  Q.room09 d0 21 (Q.hs09 d slot z ds n) ->
  nthN slot (pws c) 0=pv -> 0<pv<2^64 -> (slot<16)%N -> 0<=n<2^64 ->
  ds_status ds=INIT_STATE \/ ds_status ds=GZIP_STATE ->
  evtFA psegsAUS R
    (fun ms' => exists m' c' a0,
      Q.ret09 F FB (wz 2) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.PrimeWalkAU.SA9_RET_HSET a0 s6 s7 s8 s9 s10 (wz (V_A F)) fc m' ms' /\
      DriverAstrPrimeScopeAU.frame F FB R (Q.hs09 d slot z ds (Z.land n (-257))) s m' c' sv hw p q /\
      presFA AI (arm_ctxA F FB) (winArmSAU F FB) m m' /\
      Q.room09 d0 21 (Q.hs09 d slot z ds (Z.land n (-257))) /\ nthN slot (pws c') 0=pv)
    (MS (arm_regsSAU F FB (wz 2) (wz OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.PrimeWalkAU.SA9_RET_HSET) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2
       (wz (V_A F)) (wz 3) (wz pv) (wz pv) (wz (Z.land n (-257))) a5 a6 a7
       s6 s7 s8 s9 s10 (wz (V_A F)) t3 t4 t5 t6)
     fr (wz AddrAUS.f_dsl_hset) fc None m (seg_rom psegsAUS)).
Proof.
  intros ctx state room ptr pos small nr ok.
  pose proof (DriverAstrPrimeClearAU.clear resv F FB R d0 d s m c sv hw p q slot n z ds pv ctx state room ptr ltac:(lia) small nr)
    as (i & vat & wf & vsh & v0 & hi & found & close).
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ASegKitA.hset_findA_some _ _ _ _ _ found) as (il & ih & num & present).
  pose proof ctx as (site & frame & fake & len & reserved). pose proof state as (fp & inv & _).
  pose proof room as ((_ & prog0) & gz & mf & di). pose proof (ArmKitPA.mf_progA _ _ _ mf) as prog.
  set (old:=Q.hs09 d slot z ds n) in *. assert (live:0<zlength (d_prog old)) by (rewrite prog;exact prog0).
  destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ProgramInputA.available LR HP AI F FB R old s m c site frame fake fp inv live)
    as (_ & _ & _ & _ & stack & depth & top & apart & _ & _ & shadow & _ & _ & valid & _ & img & stkfp & imgfp & vfp & sfp & _).
  pose proof (B.hn_num13 resv F FB sv ctx) as limits. pose proof site as (_ & _ & _ & _ & _ & align & _).
  assert (v8:V_A F mod 8=0) by (unfold V_A,SAU_V_OFF; Z.div_mod_to_equations;lia).
  pose proof (Q.land_m257_range09 _ nr) as cleared.
  unfold arm_regsSAU; eapply ExecF.evtF_mono.
  { eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sites.dsl_hset_specA_r2_proof.dsl_hset_specA_r2_proof R (ac_s1 F) (V_A F) c 3 pv pv (Z.land n (-257)) (ac_lo F) m fr fc);
      [exact vat|exact wf|exact v8|lia|unfold VSIZE;lia|lia|lia|unfold zu64;lia|exact cleared|exact (B.minvc_meminv13 LR HP AI _ _ _ _ _ _ inv)|exact stack|exact depth|exact top|exact apart
       |exact shadow|exact vsh|exact valid|exact img|exact stkfp|exact imgfp|exact vfp|exact sfp]. }
  intros ms (y1 & y5 & y6 & y7 & y10 & y11 & y15 & y16 & y17 & y28 & y29 & m' & -> & mu & wm & mi' & vat' & _).
  assert (where_: Z.of_N (Z.to_N i)=i) by lia.
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.FoundHandleAU.selected c (Z.to_N i) pv (Z.land n (-257)) ltac:(now rewrite where_)) as upd.
  rewrite where_ in upd. rewrite upd in vat'.
  destruct (close ok num m' present mu wm mi' vat') as (state' & pr & room' & kept).
  exists m',(vset_h c (kset_nth (Z.to_nat i) (mv_h c) (3,pv,Z.land n (-257)))),y10. split.
  { unfold Q.ret09. rewrite (MState.ret_pc_even OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.PrimeWalkAU.SA9_RET_HSET) by (vm_compute;intuition congruence).
    exists y1,y5,y6,y7,y11,(wz pv),(wz pv),(wz (Z.land n (-257))),y15,y16,y17,y28,y29,t5,t6,fr. reflexivity. }
  exact (conj state' (conj pr (conj room' kept))).
Qed.
End Reset.
