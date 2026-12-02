(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import DictionaryState17A.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require BufferOutcomeA StreamObjectsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sites Require DictionaryCallsA inflateGetDictionary_siteOSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require ArmFrameKitSA A_minvA ShadowKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd Require ZdNoGuardU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require DeflateApi2 InflateApi2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import DeflateResetContextA DictionaryWalk17A.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require DictionaryBody17A.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require InfRunA InfResultA DriverRuntimeKitA DriverCloseSiteA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ArmStmtSA.
Import ListNotations.
Local Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Module Q := DictionaryBody17A.
Section Bind.
Context {rc:runConstT}.
Variable resv:list (Z*Z).
Lemma read : forall (F : actxA) (FB : Z) (RNG : footprint) (d0 d : DS) (s : PStateA) (m : mem) (c : vmc)
      (sv : list word) (sdict : Z) (slot : N) (hnv : Z) (z : zstrm) (ds : inflate_state) (pv : Z)
      (t0 t1 t2 a3 a4 a5 a6 a7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (FR : bvmap 5 word) (fc : bv 32),
    (Q.ctx7 resv) F FB sv -> (Q.st7Ic LR HP AI) F FB RNG d s m c sv 0 sdict -> Q.room7 d0 21 d -> Q.src7 d c slot hnv z ds pv -> frm0 fc ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF psegsAS RNG ((Q.dgd_post7 LR HP AI data) F FB RNG d s m sv sdict ds s8 s9 s10 s11)
      (MS (arm_regsSA F FB (wz 2) (wz SA7_RET_DGD) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 (wz pv) (wz sdict) (wz (FB + 528))
             a3 a4 a5 a6 a7 (wz (FB + 528)) (wz (SA7_SC_DICT + (1076))) s8 s9 s10 s11 t3 t4 t5 t6)
          FR (wz AddrAS.f_inflateGetDictionary) fc None m (seg_rom psegsAS)).
Proof.
  intros F FB R d0 d s m c sv p slot hn z ds pv t0 t1 t2 a3 a4 a5 a6 a7 s8 s9 s10 s11 t3 t4 t5 t6 fr fc
    ctx (old & pv_bounds & ptr) room (pv_pos & small & at_slot & addr) f0.
  pose proof ctx as (ok & top & fake & aligned & len & reserved).
  pose proof old as (fp & inv & (lo & mid & frame) & rest & cell & shcell).
  pose proof (DictionaryState17A.shadow FB m (Z_to_bv 8 4) aligned rest shcell) as wr.
  destruct (proj1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_minvA.MemInvAc_iff LR HP AI _ _ _ _ _ _) inv) as (la & lbl & er & opened).
  pose proof (proj1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ArmFrameKitSA.arm_fb_apartSA LR HP AI F FB R d s m c la lbl er ok opened)) as diff.
  pose proof (actx_site_pushA F FB ok fake) as site.
  assert (size: Z.of_nat (cells_size (BufferOutcomeA.frame FB lo mid sv))=224) by (rewrite BufferOutcomeA.frame_size by exact len;reflexivity).
  assert (a16:ac_s1 F mod 16=0) by (pose proof (proj1 ok) as a32;unfold SA_DS_FRAME in top;rewrite top in a32;Z.div_mod_to_equations;lia).
  assert (subsh:shw psegsAS m (FB+SA_DS_LOC) (Z.of_nat SA_DS_LOCSZ)).
  { pose proof (Q.fb_num7 FB fake) as (_ & FB0 & FBH).
    eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ShadowKitA.shw_sub psegsAS m FB SA_DS_FKN (FB+SA_DS_LOC) (Z.of_nat SA_DS_LOCSZ));[lia|unfold SA_DS_LOC;lia|unfold SA_DS_LOCSZ;lia|unfold SA_DS_LOC,SA_DS_LOCSZ,SA_DS_FKN;lia|unfold SA_DS_FKN;lia|exact wr]. }
  rewrite <-addr. unfold arm_regsSA. eapply ExecF.evtF_mono.
  { eapply (DictionaryCallsA.inflate (arm_ctxA F FB) FB R d s m c slot z ds hn p (ac_s1 F) (BufferOutcomeA.frame FB lo mid sv) (wz 0));
    [exact site|exact fp|exact inv|left;reflexivity|clear - aligned;Z.div_mod_to_equations;lia|exact diff|exact small|
     exact at_slot|exact ptr|lia|exact cell|exact shcell|exact subsh|exact frame|
     change (ac_s1 F+Z.of_nat (cells_size (BufferOutcomeA.frame FB lo mid sv))<=ac_sp F);unfold SA_DS_FRAME in top;lia|
     exact a16|change (ac_s1 F<=ac_sp F-SA_DS_FRAME);lia|
     change (ac_sp F-131072+8272<=ac_s1 F);unfold SA_DS_FRAME in top;lia|vm_compute;reflexivity|exact f0]. }
  intros ms post. unfold inflateGetDictionary_siteOSA.igd_postOSA in post. unfold Q.dgd_post7.
  destruct (InflateApi2.inflateGetDictionary_m ds) as [r bs] eqn:model. try rewrite model in post.
  destruct post as (y5 & y6 & y7 & y11 & y12 & y13 & y14 & y15 & y16 & y17 & y28 & y29 & y30 & y31 & fc' & mx & -> & f0' & rr & inv' & word' & sh' & limit & typed & ptr' & payload & frame' & kept).
  assert (sizeword:rw_cells psegsAS mx (FB+528) [C4 (wz (zlength bs))]).
  { destruct (r =? Z_OK) eqn:er_ok;[exact word'|]. apply Z.eqb_neq in er_ok.
    assert (E:bs=[]) by (unfold InflateApi2.inflateGetDictionary_m in model;repeat match type of model with context [if ?b then _ else _]=>destruct b end;inversion model;subst;congruence).
    rewrite E;exact word'. }
  exists fc',mx. split.
  { unfold Q.ret7. rewrite (MState.ret_pc_even SA7_RET_DGD) by (vm_compute;intuition congruence). do 16 eexists;reflexivity. }
  split;[exact f0'|]. split;[exact rr|]. split;[exact limit|]. split.
  - exists c. split;[|exact (conj pv_bounds ptr')].
    eapply DictionaryState17A.slot_after;[exact ctx|exact old|exact fp|exact inv'|exact frame'|exact sizeword|exact kept|].
    intros a bounds changed;change (FB+528<=a<FB+528+4) in changed;lia.
  - split;[exact (conj payload typed)|]. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ArmFrameKitSA.presFA_weakenSA;[|exact kept].
    intros a bound;left;unfold SA_DS_LOC,SA_DS_FKN;change (FB+528<=a<FB+528+4) in bound;lia.
Qed.
End Bind.
