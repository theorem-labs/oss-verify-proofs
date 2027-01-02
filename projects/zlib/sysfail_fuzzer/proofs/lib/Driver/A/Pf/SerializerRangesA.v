(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import SnapshotContextA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require SerializerRegionA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ABase AFake_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanEmbed.
Import ListNotations.
Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Module G := SerializerRegionA.
Definition area F loc := [(ac_sp F-160+48,ac_sp F-160+56);(loc,loc+24);(shadow_of loc,shadow_of loc+24)].
Definition window F sp := ARM_STACK_A + sp-ac_sp F.
Section Locations.
Context {rc:runConstT}.
Variables (F:actxA) (K:spconstSA) (SPE:Z) (LB live:list ABase.ablock) (fk loc sp:Z).
Hypothesis CTX:spctx_okSA F K SPE.
Hypothesis PL:G.placement F LB fk loc sp live.
Local Ltac measure :=
  unfold ABase.ablk,ABase.AIMG_HI,ABase.KLS,AFake_iface.FAKESZ,ARM_STACK_A,SHB in *;
  rewrite ?ShzArithA.shadow_of_div in *; unfold SHB in *;Z.div_mod_to_equations;lia.
Local Ltac local_placement :=
  pose proof (proj1 CTX) as (SP32 & LO & ROOM & AB & HI & _);
  pose proof (@ATOP_lo rc) as TL;pose proof (@ATOP_hi rc) as TH;
  destruct PL as [(-> & -> & -> & ->)|(-> & P & M64 & AF & FI & FE & -> & ->)].
Lemma physical : AddrAS.img_hi<=loc /\ AddrAS.img_hi<=shadow_of loc /\
   ac_lo F<=sp-window F sp /\ sp<=ac_sp F-160 /\ 8352<=window F sp /\
   (sp-window F sp) mod 32=0 /\ ac_sp F<=2^47 /\ loc+192<=ac_sp F-160.
Proof. local_placement;unfold window;repeat split;measure. Qed.
Lemma ranges R : fpA F R -> rng R loc 192 /\ rng R (shadow_of loc) 24 /\
   (fk<>0 -> rng R loc 256 /\ rng R (shadow_of loc) 32) /\ rng R (ac_sp F-160) 160.
Proof.
  intros (RS & RQ & _ & _ & (RF & RFQ & _) & _).
  pose proof (ASpKitFSA.al_top_speSA F K SPE CTX) as TOP.
  pose proof (ASpKitFSA.spctx_s1SA F K SPE CTX) as ([E|E] & _);unfold SA_TR_FRAME in E;
  assert (TOP0:ac_sp F<=ABase.al_top (ac_L F)) by lia;clear E TOP.
  all: assert (ST:rng R (ac_sp F-160) 160) by (eapply rng_sub;[exact RS|pose proof(proj1 CTX) as (_ &_ & LO & _);unfold ARM_STACK_A in LO;lia|lia]).
  all: local_placement.
  1,3: split;[eapply rng_sub;[exact RS|measure|measure]|];split;[eapply rng_sub;[exact RQ|measure|measure]|];tauto.
  all: assert (FB:rng R loc 256) by (eapply rng_sub;[exact RF|lia|lia]).
  all: assert (Q:rng R (shadow_of loc) 32) by
   (eapply rng_sub;[exact RFQ| |];unfold AsanEmbed.shad,AsanEmbed.shlen,AsanEmbed.ASHOFF,shadow_of,SHB,AFake_iface.FAKESZ in *;
    rewrite !Z.shiftr_div_pow2 by lia;change (2^3) with 8;Z.div_mod_to_equations;lia).
  all: split;[eapply rng_sub;[exact FB|lia|lia]|];split;[eapply rng_sub;[exact Q|lia|lia]|];tauto.
Qed.
Lemma setup_small : Forall (fun i:Z*Z=>G.small F loc (fst i)(snd i)) (area F loc).
Proof.
  pose proof (proj1 CTX) as (_ & _ & ROOM & _). unfold area. repeat constructor;
  unfold G.small;cbn [fst snd];unfold ARM_STACK_A in *;lia.
Qed.
Lemma setup_disjoint :
  disjoint_from (area F loc) (ac_sp F+ -104) 104 /\
  (fk<>0 -> disjoint_from (area F loc) (loc+248) 8) /\
  disjoint_from (area F loc) (shadow_of (sp-window F sp)) (Z.of_nat (nshz (sp-window F sp) (window F sp))) /\
  disjoint_from (area F loc) (shadow_of (ac_sp F-160)) (Z.of_nat (nshz (ac_sp F-160) 160)).
Proof.
  pose proof physical as (GI & QI & LOW & S & W & W32 & H & LE).
  assert (CH:0<=sp-window F sp) by (pose proof(proj1 CTX) as (_ & L & _);pose proof(@ATOP_lo rc);lia).
  assert (SH:0<=ac_sp F-160) by (unfold window,ARM_STACK_A in *;lia).
  rewrite !ShzArithA.nshz_val by lia. local_placement;unfold area,window;cbn [disjoint_from fst snd].
  all: split;[repeat split;try exact I;measure|];split;[intro N;try contradiction;repeat split;try exact I;measure|].
  all: repeat split;try exact I;measure.
Qed.
End Locations.
