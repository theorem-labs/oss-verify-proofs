(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import DeflateResetContextA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require PushBranchA InflatePushKeepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
Import ListNotations. Local Open Scope Z_scope.
Module Branch:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.PushBranchA. Module K:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.InflatePushKeepA.
Definition spills F pv m:=let slot off p:=rw_cells psegsAUS m (ac_s1 F+off) [C8 (wz p)] in
 slot 40 (shadow_of pv) /\ slot 64 (shadow_of (pv+8)) /\ slot 32 (shadow_of (pv+24)) /\ slot 56 (shadow_of (pv+32)) /\
 slot 16 (pv+8) /\ slot 48 (pv+24) /\ slot 72 (pv+32).
Local Ltac clear_branch:=lazymatch goal with |- context [if ?b then wz _ else wz _] =>
 let E:=fresh in assert (E:b=true) by (vm_compute;reflexivity);rewrite E end.
Section Clear.
Context {rc:runConstT} (F:actxA) (FB:Z) (R:footprint) (m:mem) (pv code:Z)
 (ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s5 s7 s8 s9 t3 t4 t5 t6:word) (fr:bvmap 5 word) (fc:bv 32).
Let sp:=ac_s1 F.
Definition start:=MS (arm_regsSAU F FB s5 ra (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 (wz pv) s7 s8 s9 (wz SHB) (wz code) t3 t4 t5 t6)
 fr (wz (addr! (AddrAUS.f_dsl_step+0x2034))) fc None m (seg_rom psegsAUS).
Theorem run Q : K.Access.ready R m pv -> ATOP<=sp -> pv+112<=sp -> sp+120<2^47 -> mem_inv psegsAUS m -> rng R sp 120 -> spills F pv m ->
 (forall (arg b2 b3 b4 b5:word),evtFA psegsAUS R Q (Branch.start F FB (K.cleared pv m) code ra t0 t1 t2 arg b2 b3 b4 b5 a6 a7 s5 (wz pv) s7 s8 s9 t3 t4 t5 t6 fr fc)) ->
 evtFA psegsAUS R Q start.
Proof.
 intros (region & aligned & access & (ni & ai & no & ao & in_word & in_count & out_word & out_count) & shadow) top limit high valid stack
 (v0 & v8 & v24 & v32 & p8 & p24 & p32) next. fold sp in v0,v8,v24,v32,p8,p24,p32.
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk_lin _ _ region) as (_ & positive & _ & upper).
  pose proof (@ATOP_lo rc);unfold ATOP_MIN in *.
  destruct (shadow 0 ltac:(lia) eq_refl) as [r0 c0];rewrite Z.add_0_r in r0,c0.
  destruct (shadow 8 ltac:(lia) eq_refl) as [r8 c8].
  destruct (shadow 24 ltac:(lia) eq_refl) as [r24 c24].
  destruct (shadow 32 ltac:(lia) eq_refl) as [r32 c32]. clear shadow.
  assert (apart:shadow_of (pv+32)+1<=pv \/ pv+112<=shadow_of pv) by
    (pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk_disj_band _ _ region);
     unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.KLS,shadow_of,SHB in *;rewrite !Z.shiftr_div_pow2 in * by lia;Z.div_mod_to_equations;lia).
  assert (ordered:forall k,0<=k<=32 -> shadow_of pv<=shadow_of (pv+k)<=shadow_of (pv+32)) by
    (intros k bound;unfold shadow_of;rewrite !Z.shiftr_div_pow2 by lia;Z.div_mod_to_equations;lia).
  pose proof (ordered 8 ltac:(lia));pose proof (ordered 24 ltac:(lia));clear ordered.
  unfold start,Branch.start,Branch.index,arm_regsSAU,K.cleared,K.Frame.cursor_fields in *.
  fold sp in next|-*. cbn [K.Frame.write_fields] in next.
  replace (wa (pv)) with (wa ((pv)+0)) in next by now rewrite Z.add_0_r.
  replace (wa (pv+8)) with (wa ((pv+8)+0)) in next by now rewrite Z.add_0_r.
  replace (wa (pv+24)) with (wa ((pv+24)+0)) in next by now rewrite Z.add_0_r.
  replace (wa (pv+32)) with (wa ((pv+32)+0)) in next by now rewrite Z.add_0_r.
  do 3 zstep. clear_branch. do 6 zstep. clear_branch. do 4 zstep. clear_branch. do 5 zstep. clear_branch. do 3 zstep.
  change 18446744073709551615 with (Z.ones 64). rewrite ?Z.land_ones by lia. eapply next.
Qed.
End Clear.
