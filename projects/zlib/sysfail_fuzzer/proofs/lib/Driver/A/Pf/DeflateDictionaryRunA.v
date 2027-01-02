(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import QueryContextA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require DeflateDictionaryWalkA DeflateDictionaryBodyA DeflateDictionaryCallSiteA SA_A16_sites.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import A_minvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require ASpPresSA ArmHsetSA A_hinsPfA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require DriverOperationsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ArmKitPA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require KitFacts.
Import ListNotations. Local Open Scope Z_scope.
Module W := DeflateDictionaryWalkA. Module P := DeflateDictionaryBodyA. Module C := DeflateDictionaryCallSiteA.
Theorem run {rc:runConstT} resv :
 C.deflateSetDictionary_siteSA_body LR HP AI -> P.DSD6_stmt resv LR HP AI.
Proof.
 intros native F FB R d0 d s m c sv idx hn z st pv dp bs t0 t1 t2 a3 a4 a5 a6 a7 s8 s9 s10 s11 t3 t4 t5 t6 fr fc
    (ctx & top & bk & len & reserved) (fp & inv & (lo & mid & df) & fk) di (room & gz & mf) f0 (pvr & small & slot & ptr) sc dp0 dl dh bn bounded bytes.
 pose proof (actx_site_pushA F FB ctx bk) as site.
 destruct (proj1 (MemInvAc_iff _ _ _ _ _ _ _ _ _) inv) as (la & lb & er & mo).
 pose proof mo as (_ & _ & wf & _ & _ & heap & _).
 pose proof (actx_okA_site F ctx) as (a32 & low & stack & _). unfold SA_DS_FRAME in top.
 assert (al:ac_s1 F mod 16=0) by (clear -a32 top; rewrite top in a32;Z.div_mod_to_equations;lia).
 assert (size:forall xs:list word,length xs=13%nat ->
   cells_size (CB 88 lo :: C8 (wz FB) :: C8 (wz FB) :: CB 16 mid :: map C8 xs)=224%nat).
 { intros xs l. do 13 (destruct xs as [|? xs];[discriminate l|]);destruct xs;[reflexivity|discriminate l]. }
 unfold arm_regsSA. subst pv.
 eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_mono.
 - refine (native (arm_ctxA F FB) R (ac_s1 F) d s m c idx hn z st dp bs _
     (wz W.SA6_RET_DSD) t0 t1 t2 (wz (ac_sp F)) (wz (ac_s1 F)) a3 a4 a5 a6 a7 (wz FB) (wz (shadow_of FB))
     (wz (V_A F)) (wz (zlength bs)) (wz (nthN idx (pws c) 0)) (wz W.SA6_SDBASE) s8 s9 s10 s11 t3 t4 t5 t6 fr fc site fp inv df _ al _ _ di small slot sc bytes bounded bn ltac:(vm_compute;reflexivity) f0).
   + change (ac_sp F-224<=ac_s1 F+Z.of_nat(cells_size (CB 88 lo :: C8 (wz FB) :: C8 (wz FB) :: CB 16 mid :: map C8 sv))<=ac_sp F). rewrite size by exact len. lia.
   + change (ac_s1 F<=ac_sp F-224);lia.
   + change (ac_sp F-ARM_STACK_A+C.DSD_DEPTH_SA<=ac_s1 F). unfold ARM_STACK_A,C.DSD_DEPTH_SA;lia.
 - intros ms. destruct (Api14.deflateSetDictionary14_m st (mkZCall [] 0 z) bs) as [st' zr].
   intros (v0 & v1 & v2 & r1 & r2 & r3 & r4 & r5 & r6 & r7 & v3 & v4 & v5 & v6 & fr' & fc' & m' & ret & f1 & range & inv' & df' & pres & ad & adrange & pos & hi & aligned & sz & prng & srng).
   cbn [P.dsd_post6]. split;[apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFpZone.fpk_refl|]. exists fc',m',c. split.
   + unfold P.ret6,arm_regsSA. rewrite (MState.ret_pc_even W.SA6_RET_DSD) in ret by (vm_compute;intuition congruence).
     do 16 eexists;exact ret.
   + split;[exact f1|]. split;[exact range|]. split.
     * split;[exact fp|]. split;[exact inv'|]. split;[exists lo,mid;exact df'|].
       eapply SA_A16_sites.dfk_pres16;[exact ctx|exact heap|exact pres|exact fk].
     * split;[eapply ASpPresSA.presFA_weaken;[exact pres|intros a ha;right;exact ha]|].
       split;[exact (conj room (conj gz (ArmKitPA.mf_monoA 21 23 d0 d mf ltac:(lia))))|].
       split.
       -- split;[exact pvr|]. split;[exact small|]. split;[unfold P.hst6;rewrite A_hinsPfA.d_h_sd_hA,ArmHsetSA.nthN_setHS_same;[reflexivity|rewrite (vw_h_len _ wf);lia]|reflexivity].
       -- exact (conj pos (conj hi (conj aligned (conj sz (conj srng (conj ad (conj prng adrange))))))).
Qed.
