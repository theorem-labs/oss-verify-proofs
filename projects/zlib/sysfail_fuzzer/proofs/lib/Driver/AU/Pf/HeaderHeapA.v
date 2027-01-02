(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import DeflateResetContextA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_minvA ShzArithA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require StreamAreaA ASpPresSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AMalloc_iface.
From Stdlib Require Import Permutation.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
Import ListNotations. Local Open Scope Z_scope.
Section Header.
Context {rc:runConstT}.
Variables (G:actxA) (R:footprint) (s:PStateA) (m:mem) (p:aptrA) (hb:Z) (pre tail lb:list (aptrA*Z*Z)).
Local Notation b := (p,hb-16,96).
Hypothesis heap : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AHEAP AI (ac_L G) R (psa_m s) (LBa G (pre++b::tail) lb) m.
Lemma focus : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AHEAP AI (ac_L G) R (psa_m s) (LBa G [b] (pre++tail++lb)) m.
Proof.
 eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_perm;[|exact heap]. unfold LBa. apply Permutation_app_tail,Permutation_map,Permutation_app_head.
 rewrite <-app_assoc. change (Permutation (pre++b::(tail++lb)) (b::pre++(tail++lb))). apply Permutation_sym,Permutation_middle.
Qed.
Lemma geometry :
  0 < hb /\ hb+80<=ATOP /\ hb mod 8=0 /\ shz0 psegsAUS m hb 80 /\
  0<=shadow_of hb /\ shadow_of hb+10<=2^64 /\
  (shadow_of hb+10<=hb \/ hb+80<=shadow_of hb) /\
  shadow_of hb+10<=ATOP /\ rng R hb 80 /\ rng R (shadow_of hb) 10.
Proof.
 pose proof (StreamAreaA.payload_geometry G R s m p (hb-16) [] (pre++tail++lb) 80 ltac:(lia) focus) as g.
 replace (hb-16+16) with hb in g by lia. destruct g as (bounds & h & align & area & im & top & data & shadow & v & last & read).
 assert (bytes:nshz hb 80=10%nat) by (apply Nat2Z.inj;rewrite nshz_val by lia;Z.div_mod_to_equations;lia).
 unfold shz_last_ok in last. replace ((hb+80-1) mod 8) with 7 in last by (Z.div_mod_to_equations;lia). assert (v=0) by lia. subst v.
 assert (zero:shz0 psegsAUS m hb 80) by (unfold shz0,shz_bytes in *;now rewrite bytes in *).
 rewrite bytes in shadow. pose proof (@ATOP_lo rc) as amin. pose proof (@ATOP_hi rc) as amax.
 rewrite shadow_of_div in *. unfold SHB,ATOP_MIN,ATOP_MAX in *. pose proof (div8_bounds hb).
 split;[lia|]. split;[exact top|]. split;[exact align|]. split;[exact zero|]. split;[lia|]. split;[lia|].
 split;[destruct bounds as [[_ lo]|[hi _]];[right|left];lia|]. split;[lia|]. exact (conj data shadow).
Qed.
Lemma preservation (F:actxA) FB mx : G=arm_ctxA F FB -> actx_okA F -> actx_siteA G -> ac_sp F=ac_s1 F+SAU_DS_FRAME ->
 munch [(hb,hb+80);(ac_s1 F+72,ac_s1 F+80)] m mx -> wmono psegsAUS m mx ->
 presFA AI G (winArmSAU F FB) m mx.
Proof.
 intros eq ctx site top mu mono. pose proof ctx as (_ & floor & depth & _). unfold SAU_DS_FRAME,ARM_STACK_A in *.
 eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpPresSAU.presFA_weaken AI G (winVA G) (winArmSAU F FB) m mx);[|subst G;intros a k;now right].
 eapply (presF_armA AI G R s [b] (pre++tail++lb) m mx _ [(hb,hb+80)] focus site mu mono).
 - apply warmA_cons_scr;[now left|]. apply warmA_cons_stk;[subst G;change (ac_lo F+4096<=ac_s1 F+72);lia|subst G;change (ac_s1 F+80<=ac_sp F);lia|apply warmA_nil].
 - intros iv [<-|[]]. exists b. split;[now left|]. change (hb-16+16<=hb /\ hb<=hb+80 /\ hb+80<=hb-16+96);lia.
Qed.
End Header.
