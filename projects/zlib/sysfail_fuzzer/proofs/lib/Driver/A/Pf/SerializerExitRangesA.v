(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import SnapshotContextA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require SerializerRegionA SerializerRangesA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ABase AFake_iface AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require A_vnvA A_serKeptA EntryKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzFkwrInstSA AddrAS.
Import ListNotations.
Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Module G:=SerializerRegionA.
Module D:=SerializerRangesA.
Definition real f := [(f,f+8);(shadow_of f,shadow_of f+24)].
Definition fake L f := [(f,f+8);(shadow_of f,shadow_of f+32);(AFake_iface.fflag L 2 f,AFake_iface.fflag L 2 f+1)].
Section Exit.
Context {rc:runConstT}.
Variables (F:actxA)(K:spconstSA)(SPE:Z)(LB:list ABase.ablock).
Hypothesis CTX:spctx_okSA F K SPE.
Local Ltac geo :=
  unfold ARM_STACK_A,ABase.ablk,ABase.AIMG_HI,ABase.KLS,AFake_iface.FAKESZ,SHB in *;
  rewrite ?ShzArithA.shadow_of_div in *; unfold SHB in *;Z.div_mod_to_equations;lia.
Lemma top_stack sp loc : let spf:=ac_sp F-160 in
  (sp=spf \/ (loc=spf-192 /\ sp=loc)) -> D.window F sp>=8352 ->
  forall m, stk_shz0 psegsAS m sp (D.window F sp) ->
  shz0 psegsAS m spf 160 -> (sp=spf \/ shz0 psegsAS m (spf-192) 192) -> stk_shz0 psegsAS m (ac_sp F) ARM_STACK_A.
Proof.
  intros spf CASE ROOM m LOW UP MD. pose proof (proj1 CTX) as (M32 & LO & ROOM0 & AB & HI & _).
  pose proof (@ATOP_lo rc). unfold stk_shz0 in *.
  assert (MID:shz0 psegsAS m (ac_sp F-ARM_STACK_A) (ARM_STACK_A-160)).
  { destruct CASE as [->|[-> ->]].
    - unfold D.window,spf in LOW. replace (ARM_STACK_A+(ac_sp F-160)-ac_sp F) with (ARM_STACK_A-160) in LOW by lia.
      replace (ac_sp F-160-(ARM_STACK_A-160)) with (ac_sp F-ARM_STACK_A) in LOW by lia. exact LOW.
    - destruct MD as [E|Z];[lia|]. unfold D.window,spf in LOW.
      replace (ARM_STACK_A+(ac_sp F-160-192)-ac_sp F) with (ARM_STACK_A-352) in LOW by lia.
      replace (ac_sp F-160-192-(ARM_STACK_A-352)) with (ac_sp F-ARM_STACK_A) in LOW by lia.
      replace (ARM_STACK_A-160) with ((ARM_STACK_A-352)+192) by lia.
      eapply ShadowKitA.shz0_app;[| | | | | |exact LOW|];
        try solve [unfold ARM_STACK_A in *;Z.div_mod_to_equations;lia].
      replace (ac_sp F-ARM_STACK_A+(ARM_STACK_A-352)) with (spf-192) by (unfold spf;lia). exact Z. }
  replace ARM_STACK_A with ((ARM_STACK_A-160)+160) at 2 by lia.
  eapply ShadowKitA.shz0_app;[| | | | | |exact MID|];
    try solve [unfold ARM_STACK_A in *;Z.div_mod_to_equations;lia].
  replace (ac_sp F-ARM_STACK_A+(ARM_STACK_A-160)) with spf by (unfold spf;lia). exact UP.
Qed.
Lemma zero_frame m f : 0<=f -> f mod 8=0 ->
  rw_cells psegsAS m (shadow_of f) (repeat (C1 (Z_to_bv 8 0)) 24) -> shz0 psegsAS m f 192.
Proof.
  intros FP F8 [[_ BA] _]. assert (N:nshz f 192=24%nat) by
   (apply Nat2Z.inj;rewrite ShzArithA.nshz_val by lia; change (Z.of_nat 24) with 24;Z.div_mod_to_equations;lia).
  unfold shz0,u8ro. rewrite N;exact BA.
Qed.
Lemma protected_real loc sp : G.placement F LB 0 loc sp LB -> EntryKitA.lb_ablk LB ->
 forall x, 0<=x<2^64 -> A_serKeptA.ser_keptA LB (G.base F) x -> outside (real loc) x.
Proof.
  intros [(E & L & S & B)|(E & P & _)] BK x X HX;[|lia]. subst sp loc.
  pose proof (proj1 CTX) as (M32 & LO & ROOM & AB & HI & _).
  pose proof (@ATOP_lo rc) as TL. pose proof (@ATOP_hi rc) as TH.
  destruct HX as [O|[(b & I & Y)|(y & (c & a & n & I & Y) & ->)]].
  - unfold G.base,A_vnvA.vnv_entW in O;cbn [outside] in O;unfold real;cbn [outside];repeat split;try exact I;geo.
  - pose proof (BK _ I) as BND. unfold real;cbn [outside];repeat split;try exact I;geo.
  - pose proof (BK _ I) as BND. cbn [ABase.ab_addr ABase.ab_size] in BND. unfold real;cbn [outside];repeat split;try exact I;geo.
Qed.
Lemma protected_fake R st m f : AMalloc_iface.AHEAP AI (ac_L F) R st (G.block f::LB) m ->
 EntryKitA.lb_ablk LB -> f mod 64=0 -> ABase.ablk f (f+256) ->
 forall x, 0<=x<2^64 -> A_serKeptA.ser_keptA LB (G.base F) x -> outside (fake (ac_L F) f) x.
Proof.
 intros H BK F64 HB x X KP.
 destruct (GzFkwrInstSA.gzv_fake_flag_SA _ _ _ _ _ 2 f 256 H (or_introl eq_refl))
   as (_ & _ & FAB & FLT & SEPF & _ & FL & FST & FEND).
 assert (SEP:forall b, In b LB -> f+256<=ABase.ab_addr b \/ ABase.ab_addr b+ABase.ab_size b<=f).
 { intros b IN. pose proof (AMalloc_iface.AI_blocks_nodup AI _ _ _ _ _ H) as ND. inversion ND as [|? ? NO _];subst.
   apply (AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ (G.block f) b H (or_introl eq_refl) (or_intror IN)).
   intro E;apply NO;rewrite E;exact IN. }
 pose proof (@ATOP_lo rc) as TL. pose proof (@ATOP_hi rc) as TH.
 destruct KP as [O|[(b & I & Y)|(y & (c & a & n & I & Y) & ->)]].
 - unfold G.base,A_vnvA.vnv_entW in O. cbn [outside] in O. unfold fake;cbn [outside]. repeat split;try exact I;geo.
 - pose proof (BK _ I) as AB. pose proof (SEP _ I) as DS. pose proof (SEPF _ (or_intror I)) as DF.
   unfold fake;cbn [outside]. clear -Y AB DS DF HB FAB TL TH. repeat split;try exact I;geo.
 - pose proof (BK _ I) as AB. pose proof (SEP _ I) as DS. cbn [ABase.ab_addr ABase.ab_size] in AB,DS.
   unfold fake;cbn [outside]. clear -Y AB DS F64 HB FAB TL TH. repeat split;try exact I;geo.
Qed.
Lemma restore_shadows fk loc sp live : G.placement F LB fk loc sp live ->
  let W:=if fk=?0 then real loc else fake (ac_L F) loc in
  (fk<>0 -> ABase.ablk (AFake_iface.fflag (ac_L F) 2 loc) (AFake_iface.fflag (ac_L F) 2 loc+1)) ->
  disjoint_from W (shadow_of (sp-D.window F sp)) (Z.of_nat (nshz (sp-D.window F sp) (D.window F sp))) /\
  disjoint_from W (shadow_of (ac_sp F-160)) (Z.of_nat (nshz (ac_sp F-160) 160)).
Proof.
  intros PL W FL. pose proof (D.physical F K SPE LB live fk loc sp CTX PL) as (_ & _ & LO0 & SS & WS & _ & _).
  pose proof (proj1 CTX) as (M32 & LO & ROOM & AB & HI & _).
  pose proof (@ATOP_lo rc) as TL. pose proof (@ATOP_hi rc) as TH.
  rewrite !ShzArithA.nshz_val by (unfold D.window,ARM_STACK_A in *;lia). unfold W.
  destruct PL as [(-> & -> & -> & ->)|(-> & P & M64 & HB & FI & FE & -> & ->)].
  - change (0=?0) with true;cbn beta iota zeta. unfold real,D.window;cbn [disjoint_from]. repeat split;try exact I;geo.
  - replace (loc=?0) with false by (symmetry;apply Z.eqb_neq;lia). specialize (FL ltac:(lia)).
    unfold fake,D.window;cbn [disjoint_from]. repeat split;try exact I;geo.
Qed.
Lemma restore_cells fk loc sp live R st m :
  G.placement F LB fk loc sp live -> AMalloc_iface.AHEAP AI (ac_L F) R st live m ->
  let W:=if fk=?0 then real loc else fake (ac_L F) loc in
  disjoint_from W (G.slot F) 20 /\ disjoint_from W AddrAS.d_ser_win 32768.
Proof.
  intros PL HA W.
  pose proof (proj1 CTX) as (M32 & LO & ROOM & AB & HI & _).
  pose proof (@ATOP_lo rc) as TL. pose proof (@ATOP_hi rc) as TH.
  unfold W. destruct PL as [(-> & -> & -> & ->)|(-> & P & M64 & HB & FI & FE & -> & ->)].
  - change (0=?0) with true;cbn beta iota zeta. unfold real,G.slot,SA_TR_SER;cbn [disjoint_from]. repeat split;try exact I;geo.
  - replace (loc=?0) with false by (symmetry;apply Z.eqb_neq;lia).
    pose proof (GzFkwrInstSA.gzv_fake_flag_SA _ _ _ _ _ 2 loc 256 HA (or_introl eq_refl)) as (_ & _ & FL & _).
    unfold fake,G.slot,SA_TR_SER;cbn [disjoint_from]. repeat split;try exact I;geo.
Qed.
End Exit.
