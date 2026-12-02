(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrDictionaryCallsAU DriverAstrDictionaryState7AU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrCallsAU DriverAstrRepAU DriverAstrStreamLawsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import DriverAstrDictionaryState7AU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require BufferOutcomeAU StreamObjectsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sites Require DictionaryCallsA deflateGetDictionary_siteOSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ArmFrameKitSA A_minvA ShadowKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd Require ZdNoGuardU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require DeflateApi2 InflateApi2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import DriverAstrResetContextAU DictionaryWalk7A.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DictionaryBody7A.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
Import ListNotations.
Local Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Module Q := DictionaryBody7A.
Section Bind.
Context {rc:runConstT}.
Variable resv:list (Z*Z).
Lemma read : forall (F : actxA) (FB : Z) (RNG : footprint) (d0 d : DS) (s : PStateA) (m : mem) (c : vmc)
      (sv : list word) (sdict : Z) (slot : N) (hnv : Z) (z : zstrm) (ds : deflate_state) (pv : Z)
      (t0 t1 t2 a3 a4 a5 a6 a7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (FR : bvmap 5 word) (fc : bv 32),
    (Q.ctx7 resv) F FB sv -> (Q.st7Ic LR HP AI) F FB RNG d s m c sv 0 sdict -> Q.room7 d0 21 d -> Q.src7 d c slot hnv z ds pv -> frm0 fc ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF psegsAUS RNG ((Q.dgd_post7 LR HP AI data) F FB RNG d s m sv sdict ds s8 s9 s10 s11)
      (MS (arm_regsSAU F FB (wz 2) (wz SA7_RET_DGD) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 (wz pv) (wz sdict) (wz (FB + 448))
             a3 a4 a5 a6 a7 (wz (FB + 448)) (wz (SA7_SC_DICT + (-1452))) s8 s9 s10 s11 t3 t4 t5 t6)
          FR (wz AddrAUS.f_deflateGetDictionary) fc None m (seg_rom psegsAUS)).
Proof.
  intros F FB R d0 d s m c sv p slot hn z ds pv t0 t1 t2 a3 a4 a5 a6 a7 s8 s9 s10 s11 t3 t4 t5 t6 fr fc
    ctx (old & pv_bounds & ptr) room (pv_pos & small & at_slot & addr) f0.
  pose proof ctx as (ok & top & fake & aligned & len & reserved).
  pose proof old as (fp & inv & (lo & mid & frame) & rest & cell & shcell).
  pose proof (DriverAstrDictionaryState7AU.shadow FB m (Z_to_bv 8 4) aligned rest shcell) as wr.
  destruct (proj1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.MemInvAc_iff LR HP AI _ _ _ _ _ _) inv) as (la & lbl & er & opened).
  pose proof (proj1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmFrameKitSA.arm_fb_apartSA LR HP AI F FB R d s m c la lbl er ok opened)) as diff.
  pose proof (actx_site_pushA F FB ok fake) as site.
  assert (size: Z.of_nat (cells_size (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.BufferOutcomeAU.frame FB lo mid sv))=224) by (rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.BufferOutcomeAU.frame_size by exact len;reflexivity).
  assert (a16:ac_s1 F mod 16=0) by (pose proof (proj1 ok) as a32;unfold SAU_DS_FRAME in top;rewrite top in a32;Z.div_mod_to_equations;lia).
  pose proof opened as (_ & _ & _ & _ & _ & _ & lib & _).
  destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.StreamObjectsAU.deflate (arm_ctxA F FB) m d (pws c) la lbl slot z hn (proj1 lib) small ds at_slot)
    as (ha & _ & (native & _ & _ & _ & _ & _ & shape) & _).
  pose proof (ZdNoGuardU.rdi_win13_false ds z shape) as no13.
  rewrite <-addr. unfold arm_regsSAU. eapply ExecF.evtF_mono.
  { eapply (DriverAstrDictionaryCallsAU.deflate (arm_ctxA F FB) FB R d s m c (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.BufferOutcomeAU.frame FB lo mid sv) slot z ds hn p (wz 0));
    [exact site|exact top|exact fp|exact inv|left;reflexivity|clear - aligned;Z.div_mod_to_equations;lia|exact diff|
     exact frame|change (Z.of_nat (cells_size (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.BufferOutcomeAU.frame FB lo mid sv))<=224);lia|
     exact small|exact at_slot|exact no13|exact ptr|lia|exact cell|exact shcell|exact wr|vm_compute;reflexivity|exact f0]. }
  intros ms post. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sites.deflateGetDictionary_siteOSAU.dgd_postSAU in post. unfold Q.dgd_post7.
  destruct (DeflateApi2.deflateGetDictionary_m ds) as [r bs] eqn:model. try rewrite model in post.
  destruct post as (y5 & y6 & y7 & y11 & y12 & y13 & y14 & y15 & y16 & y17 & y28 & y29 & y30 & y31 & fc' & mx & -> & f0' & rr & inv' & word' & sh' & limit & typed & ptr' & payload & kept & frame').
  assert (sizeword:rw_cells psegsAUS mx (FB+448) [C4 (wz (zlength bs))]).
  { destruct (r =? Z_OK) eqn:er_ok;[exact word'|]. apply Z.eqb_neq in er_ok.
    assert (E:bs=[]) by (unfold DeflateApi2.deflateGetDictionary_m in model;repeat match type of model with context [if ?b then _ else _]=>destruct b end;inversion model;subst;congruence).
    rewrite E;exact word'. }
  exists fc',mx. split.
  { unfold Q.ret7. rewrite (MState.ret_pc_even SA7_RET_DGD) by (vm_compute;intuition congruence). do 16 eexists;reflexivity. }
  split;[exact f0'|]. split;[exact rr|]. split;[exact limit|]. split.
  - exists c. split;[|exact (conj pv_bounds ptr')].
    eapply DriverAstrDictionaryState7AU.slot_after;[exact ctx|exact old|exact fp|exact inv'|exact frame'|exact sizeword|exact kept|].
    intros a bounds changed;change (FB+448<=a<FB+448+4) in changed;lia.
  - split;[exact (conj payload typed)|]. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmFrameKitSA.presFA_weakenSA;[|exact kept].
    intros a bound;left;unfold SAU_DS_LOC,SAU_DS_FKN;change (FB+448<=a<FB+448+4) in bound;lia.
Qed.
End Bind.
