(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import SnapshotContextA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require A_serKeptA A_vnvA EntryKitA ArmFrameEntSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ABase AFake_iface AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanEmbed.
Import ListNotations.
Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Definition block f := ABase.mkABlock (ABase.ABFake 2) f (AFake_iface.fk_fsize 2).
Definition placement {rc:runConstT} (F:actxA) (LB:list ABase.ablock) fk loc sp live :=
  (fk=0 /\ loc=ac_sp F-160-192 /\ sp=loc /\ live=LB) \/
  (fk=loc /\ 0<fk /\ fk mod 64=0 /\ ABase.ablk fk (fk+256) /\
   ABase.al_fake (ac_L F)<=fk /\ fk+256<=ABase.al_fake (ac_L F)+AFake_iface.FAKESZ /\
   sp=ac_sp F-160 /\ live=block fk::LB).
Definition base F := A_vnvA.vnv_entW (ac_L F) (ac_lo F) (ac_sp F).
Definition slot F := ac_sp F+SA_TR_SER.
Definition dict F := (AddrAS.d_ser_win, AddrAS.d_ser_win+32768)::(base F++[(slot F,slot F+20)]).
Definition small F loc a b :=
  (ac_lo F<=a /\ b<=ac_sp F) \/
  (shadow_of (ac_lo F)<=a /\ b<=shadow_of (ac_sp F)) \/
  (loc<=a /\ b<=loc+192) \/ (shadow_of loc<=a /\ b<=shadow_of loc+24).
Section Placement.
Context {rc:runConstT}.
Variables (F:actxA) (K:spconstSA) (SPE:Z) (R:footprint) (st:AsanCtrl.astate) (LB live:list ABase.ablock) (fk loc sp:Z).
Hypothesis CTX:spctx_okSA F K SPE.
Hypothesis PLACE:placement F LB fk loc sp live.
Local Ltac arith :=
  unfold ABase.ablk,ABase.AIMG_HI,ABase.KLS,AFake_iface.FAKESZ,ARM_STACK_A,SHB in *;
  rewrite ?ShzArithA.shadow_of_div in *; unfold SHB in *; Z.div_mod_to_equations;lia.
Lemma geometry : loc mod 32=0 /\ sp mod 32=0 /\ 0<loc /\ loc+192<=2^47 /\
  ac_lo F+8192<=sp /\ sp<=ac_sp F-160 /\ (sp=ac_sp F-160 \/ sp=loc) /\
  ((ATOP+4096<=loc /\ loc+192<=ac_sp F-160) \/ ABase.ablk loc (loc+256)).
Proof.
  pose proof (proj1 CTX) as (M & LO & ROOM & AB & HI & _). pose proof (@ATOP_lo rc). pose proof (@ATOP_hi rc).
  destruct PLACE as [(-> & -> & -> & ->)|(-> & P & M64 & BK & I & E & -> & ->)];
   repeat split;try tauto; try arith.
Qed.
Lemma protect m : EntryKitA.lb_ablk LB -> AMalloc_iface.AHEAP AI (ac_L F) R st live m ->
  forall x, 0<=x<2^64 -> A_serKeptA.ser_keptA LB (base F) x ->
  forall a b, small F loc a b -> ~ (a<=x<b).
Proof.
  intros BK HA.
  pose proof (proj1 CTX) as (SP32 & LO & ROOM & AB & HI & _). pose proof (@ATOP_lo rc) as TL. pose proof (@ATOP_hi rc) as TH.
  assert (SAFE : forall x, A_serKeptA.ser_keptA LB (base F) x ->
    ~ (ac_lo F<=x<ac_sp F) /\ ~(shadow_of (ac_lo F)<=x<shadow_of (ac_sp F))).
  { intros x [O|[(b & IN & B)|(y & (c & A & n & IN & Y) & ->)]].
    - change (outside (A_vnvA.vnv_entW (ac_L F) (ac_lo F) (ac_sp F)) x) in O. exact (conj (proj1 O) (proj1(proj2 O))).
    - pose proof (BK _ IN) as BND. clear -B BND LO ROOM AB HI TL TH. split;arith.
    - pose proof (BK _ IN) as BND. cbn [ABase.ab_addr ABase.ab_size] in BND. clear -Y BND LO ROOM AB HI TL TH. split;arith. }
  intros x XR KP a b T. destruct (SAFE x KP) as [DS SH].
  destruct T as [T|[T|[T|T]]];try solve [lia].
  all: destruct PLACE as [(-> & -> & -> & ->)|(-> & P & M64 & AF & FI & FE & -> & ->)].
  1,3: clear -T DS SH SP32 ROOM LO HI AB TL TH;arith.
  all: assert (SEP:forall b, In b LB -> loc+256<=ABase.ab_addr b \/ ABase.ab_addr b+ABase.ab_size b<=loc).
  all: try (intros b0 IN; pose proof (AMalloc_iface.AI_blocks_nodup AI _ _ _ _ _ HA) as ND;
       inversion ND as [|? ? NO _]; subst;
       apply (AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ (block loc) b0 HA (or_introl eq_refl) (or_intror IN));
       intro E;apply NO;rewrite E;exact IN).
  all: destruct KP as [O|[(B & IN & X)|(y & (c & f & n & IN & Y) & ->)]].
  all: try (unfold base,A_vnvA.vnv_entW in O; cbn [outside] in O; clear -O T M64 FI FE;arith).
  all: try (pose proof (BK _ IN) as BD;pose proof (SEP _ IN) as SE; cbn [ABase.ab_addr ABase.ab_size] in SE,BD;
       first [clear -T X BD SE AF TL TH|clear -T Y BD SE AF M64 TL TH];arith).
Qed.
Lemma client a b : small F loc a b -> AMalloc_iface.aclient_range (AMalloc_iface.aci AI) live (ATOP+4096) a (b-a).
Proof.
  pose proof (proj1 CTX) as (SP32 & LO & ROOM & AB & HI & _). pose proof (@ATOP_lo rc). pose proof (@ATOP_hi rc).
  intros [S|[S|[S|S]]].
  - left;left;lia.
  - right;right;left. unfold AsanEmbed.ASHOFF;arith.
  - destruct PLACE as [(-> & -> & -> & ->)|(-> & P & M64 & AF & FI & FE & -> & ->)].
    + left;left;arith.
    + left;right;right. exists 2,loc,256. split;[left;reflexivity|lia].
  - destruct PLACE as [(-> & -> & -> & ->)|(-> & P & M64 & AF & FI & FE & -> & ->)].
    + right;right;left. unfold AsanEmbed.ASHOFF;arith.
    + right;right;right;right. exists 2,loc,256. split;[left;reflexivity|unfold AsanEmbed.ASHOFF;arith].
Qed.
Lemma kept_step D m0 m m' : EntryKitA.lb_ablk LB -> AMalloc_iface.AHEAP AI (ac_L F) R st live m ->
  A_serKeptA.ser_keepA LB (base F) m0 m -> munch D m m' ->
  Forall (fun i:Z*Z => small F loc (fst i)(snd i)) D -> A_serKeptA.ser_keepA LB (base F) m0 m'.
Proof.
  intros BK HA KP MU FD. eapply A_serKeptA.ser_keep_stepA;[exact KP|exact MU|].
  intros x X Y. clear MU. induction FD as [|[a b] t P _ IH];[exact I|split;[eapply protect;eassumption|exact IH]].
Qed.
Lemma frame D m m' : AMalloc_iface.AHEAP AI (ac_L F) R st live m -> munch D m m' -> wmono psegsAS m m' ->
  Forall (fun i:Z*Z => small F loc (fst i)(snd i)) D -> AMalloc_iface.AHEAP AI (ac_L F) R st live m'.
Proof.
  intros H MU WM P. eapply AMalloc_iface.AI_frame;[exact H|exact MU|exact WM|].
  eapply Forall_impl;[|exact P]. intros [a b];apply client.
Qed.
End Placement.
