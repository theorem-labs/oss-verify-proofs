(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrResetSlotAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrCallsAU DriverAstrRepAU DriverAstrStreamLawsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import DriverAstrResetContextAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DefHeaderEntryA DriverAstrResetSlotAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import AZrunA ASegKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require FoundHandleAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sites Require dsl_hset_specA_r2_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ProgramInputA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
Import ListNotations. Local Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Section Transition.
Context {rc:runConstT}.
Variables (resv:list (Z*Z)) (F:actxA)(FB:Z)(R:footprint)(d0 d:DS)(s:PStateA)(m:mem)(c:vmc)
 (sv:list word)(hw:word)(slot:N)(hn:Z)(z:zstrm)(ds:deflate_state)(pv:Z)
 (x8 x18 x19 x20 x24 x25:word)(fr:bvmap 5 word)(fc:bv 32).
Let old:=B.hs13 d slot z ds hn.
Let num:=Z.land hn (-257).
Let fresh:=B.hs13 d slot z ds num.
Definition point mark ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 pc mx :=
 MS (mkR ra (wz(ac_s1 F)) (wz(ac_gp F)) (wz RATP_A) t0 t1 t2 x8 (wz(ac_s1 F)) a0 a1 a2 a3 a4 a5 a6 a7
   x18 x19 x20 (wz 2) (wz mark) (wz pv) x24 x25 (wz SHB) (wz(V_A F)) t3 t4 t5 t6) fr (wz pc) fc None mx (seg_rom psegsAUS).
Definition allocated (ms:machine_state) :=
 exists mx,(exists ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6,
  ms=point 1 ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DefHeaderEntryA.allocate mx) /\
 (exists cx,B.st13c LR HP AI F FB R fresh s mx cx sv hw /\ B.src13 fresh cx slot num z ds pv (wz num)) /\
 presFA AI (arm_ctxA F FB) (winArmSAU F FB) m mx /\ B.room13 d0 21 fresh.
Theorem clear ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 :
 B.ctx13 resv F FB sv -> B.st13c LR HP AI F FB R old s m c sv hw ->
 B.src13 old c slot hn z ds pv hw -> B.room13 d0 21 old -> (ds_status ds=INIT_STATE \/ ds_status ds=GZIP_STATE) ->
 evtFA psegsAUS R allocated (point 0 ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DefHeaderEntryA.clear m).
Proof.
 intros ctx state src room ok.
 pose proof (DriverAstrResetSlotAU.update resv F FB R d0 d s m c sv hw slot hn z ds pv ctx state src room)
  as (i & vat & wf & vsh & mi & v0 & hi & found & close).
 pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ASegKitA.hset_findA_some _ _ _ _ _ found) as (il & ih & stored & present).
 pose proof state as (fp & inv & (_ & cell) & _). pose proof src as (ptr & word_value & _ & nr & _). rewrite word_value in cell.
 pose proof (B.hn_num13 resv F FB sv ctx) as (low & high & align).
 pose proof (B.rng_hn13 resv F FB sv R ctx fp) as range.
 pose proof (B.land_m257_range13 _ nr) as cleared.
 unfold point,OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DefHeaderEntryA.clear.
 pose proof ctx as (site & frame & fake & len & reserved).
  pose proof room as ((_ & prog0) & gz & mf & di). pose proof (ArmKitPA.mf_progA _ _ _ mf) as prog.
  assert (live:0<zlength (d_prog old)) by (rewrite prog;exact prog0).
  destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ProgramInputA.available LR HP AI F FB R old s m c site frame fake fp inv live)
    as (_ & _ & _ & _ & stack & depth & top & apart & _ & _ & shadow & _ & _ & valid & _ & img & stkfp & imgfp & vfp & sfp & _).
 pose proof site as (_ & _ & _ & _ & _ & v_align & _).
  assert (v8:V_A F mod 8=0) by (unfold V_A,SAU_V_OFF; Z.div_mod_to_equations;lia).
 do 7 zstep. rewrite ?(land_m257A hn nr). eapply ExecF.evtF_cut.
  { eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sites.dsl_hset_specA_r2_proof.dsl_hset_specA_r2_proof R (ac_s1 F) (V_A F) c 3 pv pv num (ac_lo F) m fr fc);
      [exact vat|exact wf|exact v8|lia|unfold VSIZE;lia|lia|lia|unfold zu64;lia|exact cleared|exact mi|exact stack|exact depth|exact top|exact apart
       |exact shadow|exact vsh|exact valid|exact img|exact stkfp|exact imgfp|exact vfp|exact sfp]. }
  intros ms (y1 & y5 & y6 & y7 & y10 & y11 & y15 & y16 & y17 & y28 & y29 & m' & -> & mu & wm & mi' & vat' & _).
  assert (where_: Z.of_N (Z.to_N i)=i) by lia.
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.FoundHandleAU.selected c (Z.to_N i) pv num ltac:(now rewrite where_)) as upd.
  rewrite where_ in upd. rewrite upd in vat'.
  destruct (close ok stored m' present mu wm mi' vat') as (new_state & kept & new_room & _).
 rewrite (MState.ret_pc_even (addr! (AddrAUS.f_dsl_step+0x2134))) by (vm_compute;intuition congruence).
 zstep. apply ExecF.evtF_done. exists m'.
 split;[unfold point,OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DefHeaderEntryA.allocate;do 16 eexists;reflexivity|exact (conj new_state (conj kept new_room))].
Qed.
End Transition.
