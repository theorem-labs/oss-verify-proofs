(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrInflateResetFileAU DriverAstrInputAU DriverAstrResetEntryAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrCallsAU DriverAstrRepAU DriverAstrStreamLawsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import DeflateResetContextA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrInflateResetFileAU InflateResetBaseAU InflateSlotAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import InflateResetLabelsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sites Require dsl_hset_specA_r2 dsl_hset_specA_r2_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ProgramInputA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require SA_A15_hwalk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require H_hset.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
Import ListNotations. Local Open Scope Z_scope.
Module Q:=InflateResetBaseAU.
Lemma updated hs j p n : SA_A15_hwalk.hfind4 hs p=Some j ->
 H_hset.hset_upd hs 4 p p n=Some (KitFacts.set_nth j hs (4,p,n)).
Proof.
 revert j. induction hs as [|[[k ptr] num] rest IH];intros j found;[discriminate|].
 cbn [SA_A15_hwalk.hfind4] in found;cbn [H_hset.hset_upd].
 destruct ((k=?4)&&(ptr=?p))%bool eqn:same.
 - apply Bool.andb_true_iff in same as [ks _];apply Z.eqb_eq in ks;subst k. injection found as <-;reflexivity.
 - destruct (SA_A15_hwalk.hfind4 rest p) as [a|] eqn:head;[|discriminate]. injection found as <-.
   rewrite (IH a eq_refl);reflexivity.
Qed.
Section Reset.
Context {rc:runConstT}.
Variable resv:list(Z*Z).
Theorem call F FB R d0 d s m c sv hw slot n z st pv w oldwb
  t0 t1 t2 a5 a6 a7 t3 t4 t5 t6 fr fc :
 Q.ctx15 resv F FB sv -> Q.st15c DriverAstrRepAU.rep HP AI F FB R (Q.hrefile15 d slot n z st) s m c sv hw ->
 Q.room15 d0 23 (Q.hrefile15 d slot n z st) -> (slot<16)%N -> nthN slot (pws c) 0=pv -> 0<=w+64<2^64 ->
 evtFA psegsAUS R (fun ms=>exists m' a0,
  Q.ret15 F FB (wz 1) HSET a0 (wz pv) (wz oldwb) (wz w) (wz 0) (wz SHB) (wz(V_A F)) fc m' ms /\
  Q.st15 DriverAstrRepAU.rep HP AI F FB R (Q.hrefile15 d slot (w+64) z st) s m' sv hw /\
  presFA AI (arm_ctxA F FB) (winArmSAU F FB) m m' /\ Q.room15 d0 23 (Q.hrefile15 d slot (w+64) z st))
  (MS (arm_regsSAU F FB (wz 1) (wz HSET) (wz(ac_gp F)) (wz RATP_A) t0 t1 t2 (wz(V_A F)) (wz 4) (wz pv) (wz pv)
   (wz(w+64)) a5 a6 a7 (wz pv) (wz oldwb) (wz w) (wz 0) (wz SHB) (wz(V_A F)) t3 t4 t5 t6)
  fr (wz AddrAUS.f_dsl_hset) fc None m (seg_rom psegsAUS)).
Proof.
 intros ctx state room small ptr wr.
 destruct (DriverAstrInflateResetFileAU.file resv F FB R d0 d s m c sv hw slot n z st pv (w+64) ctx state room small ptr wr)
 as (vat & wf & vsh & mi & v0 & hi & pr & found & close).
 pose proof ctx as (site & frame & fake & len & reserved). pose proof state as (fp & inv & _).
 pose proof room as ((_ & prog0) & gz & mf & di). pose proof (ArmKitPA.mf_progA _ _ _ mf) as prog.
 set (old:=Q.hrefile15 d slot n z st) in *. assert (live:0<zlength(d_prog old)) by (rewrite prog;exact prog0).
 destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ProgramInputA.available DriverAstrRepAU.rep HP AI F FB R old s m c site frame fake fp inv live)
 as (_ & _ & _ & _ & stack & depth & top & apart & _ & _ & shadow & _ & _ & valid & _ & img & stkfp & imgfp & vfp & sfp & _).
 pose proof (B.hn_num13 resv F FB sv ctx) as limits. pose proof site as (_ & _ & _ & _ & _ & align & _).
 assert (v8:V_A F mod 8=0) by (unfold V_A,SAU_V_OFF;Z.div_mod_to_equations;lia).
 unfold arm_regsSAU;eapply ExecF.evtF_mono.
 { eapply (dsl_hset_specA_r2_proof.dsl_hset_specA_r2_proof R (ac_s1 F) (V_A F) c 4 pv pv (w+64) (ac_lo F) m fr fc);
   [exact vat|exact wf|exact v8|lia|unfold VSIZE;lia|lia|lia|unfold zu64;lia|unfold zu64;lia|exact mi|exact stack|exact depth|exact top|exact apart
    |exact shadow|exact vsh|exact valid|exact img|exact stkfp|exact imgfp|exact vfp|exact sfp]. }
 intros ms (y1 & y5 & y6 & y7 & y10 & y11 & y15 & y16 & y17 & y28 & y29 & m' & -> & mu & wm & mi' & vat' & _).
 unfold H_hset.hset_vmc in vat'. rewrite (updated _ _ _ (w+64) found) in vat'.
 replace (N.to_nat slot) with (Z.to_nat (Z.of_N slot)) in vat' by lia.
 destruct (close m' mu wm mi' vat') as (state' & kept & room'). exists m',y10;split.
 { unfold Q.ret15. rewrite (MState.ret_pc_even HSET) by (vm_compute;intuition congruence). do 16 eexists;reflexivity. }
 exact (conj state' (conj kept room')).
Qed.
End Reset.
