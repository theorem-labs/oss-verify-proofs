(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Cells FP Walk Tac Mem Arr ZBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface Prog.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzipReadFileRetryModel GzReadM ZHooksS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg LayoutA ShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS GzReadSA GzCallInstSA ZliftSKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AMalloc_iface AInstanceFSA ABase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require ImplA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipReadFrameA GzipReadSmallCopyA GzipReadFileLoopRunA
  GzipReadFileLoopLiftA GzipReadBufferLoopFrameA GzipReadBufferLoopEndA GzipReadFileStartA
  GzipReadPrefixOutputA GzipOpenSystemA GzRdOpsNrLeafPfA CharNativeRepresentationA.
Import ListNotations. Local Open Scope Z_scope.
Module Frame := GzipReadBufferLoopFrameA.
Module Run := GzipReadFileLoopRunA.
Module Lift := GzipReadFileLoopLiftA.
Module N := GzRdOpsNrLeafPfA.
Module C := GzCallInstSA.
Local Notation count xs := (Z.of_nat (length xs)).
Local Notation wz := (Z_to_bv 64).
Local Notation io := AddrAS.d_sc_io.
Local Notation lift resv := (ZHooksS.zliftS (ModelA.amallocD resv) ModelA.afreeD ZHooksD.G0).
Lemma model f ff n prior g hk : n<=32768 -> 0<n-count prior<2*gz_size g ->
  gz_how g=COPY -> gz_have g=0 -> gz_eof g=0 -> gz_again g=0 -> GzReadM.gz_serious g=true ->
  Lift.program (S f) ff n prior g hk=ZIface.sret (prior,g).
Proof.
  intros width small how zero eof no_retry status. set (len:=n-count prior) in *.
  unfold Lift.program,Lift.loop,ZIface.sbind.
  cbn [GzReadM.gz_read_loop]. rewrite zero,eof,how,!Z.eqb_refl;cbn [negb andb].
  fold len. rewrite Z.min_l by (unfold len;lia). rewrite (proj2 (Z.ltb_lt len _) (proj2 small)),Bool.orb_true_r.
  unfold GzReadM.gz_fetch_m. rewrite status,no_retry,Z.eqb_refl. unfold ZIface.sbind,ZIface.sret;cbn [andb Prog.mbind fst snd].
  rewrite zero,Z.eqb_refl,(proj2 (Z.eqb_neq len 0) ltac:(lia)). cbn [orb andb Prog.mbind fst snd].
  change (@ZIface.sret ZHooksS.zgS _ (GzipReadFileRetryModel.returned n prior g) =ZIface.sret (prior,g)).
  unfold GzipReadFileRetryModel.returned;rewrite eof,Z.eqb_refl,Bool.andb_false_r;reflexivity.
Qed.

Theorem returned {rc:runConstT} resv D T n L R st lb lib fk lo B p ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
    m d g prior ms :
  4368<=D -> n<=32768 -> 0<n-count prior<2*gz_size g ->
  gz_mode g=GZ_READ -> gz_how g=COPY -> gz_have g=0 -> gz_eof g=0 -> gz_again g=0 -> GzReadM.gz_serious g=true ->
  Run.frame_at resv D T (AddrAS.f_gz_read+848) L R st lb lib fk lo B p n ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m d g prior ms ->
  evtF psegsAS R (Run.result D L R m d lb lib fk p g n lo B ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 ((prior,g),d) st R) ms.
Proof.
  intros deep width small mode how zero eof no_retry status
  (suffix & j0 & j8 & j56 & r2 & r4 & r9 & link & t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 &
    t3 & t4 & t5 & t6 & fr & fc & -> & pre & pin & hand & caller & prefix & window).
  set (len:=n-count prior) in *. set (SP:=bv_unsigned sp) in *. set (top:=SP + -272).
  destruct (Frame.bounds resv D T L R m st d lb lib fk ra sp tp fc lo B p g deep pre hand) as (above & bound & floor & room & owned).
  pose proof (proj1 (proj1 hand)) as rep.
  destruct (GzipReadBufferLoopEndA.fields m _ p g rep mode) as (_ & _ & _ & _ & error & _ & _ & _ & signed).
  destruct (GzipReadFileStartA.fields m _ p g rep mode how zero eof) as (copy & ended & empty & retry & _ & size & _).
  rewrite no_retry in retry. assert (codes:gz_err g<>0 /\ gz_err g<> -5).
  { unfold GzReadM.gz_serious in status. apply Bool.negb_true_iff,Bool.orb_false_iff in status as [a b].
    exact (conj (proj1 (Z.eqb_neq _ _) a) (proj1 (Z.eqb_neq _ _) b)). }
  pose proof caller as (block & (saved & free & valid & geo & foot) & apart & fp).
  pose proof geo as (_ & _ & ceiling & high & _).
  assert (innergeo:N.nrl_geoA 208 top lo).
  { unfold N.nrl_geoA,top. fold SP in room. pose proof geo as (_ & alg & _). unfold HIGHMEM_LO in *.
    pose proof (@ATOP_lo rc);unfold ATOP_MIN in *;repeat split;try lia;Z.div_mod_to_equations;lia. }
  destruct (GzipOpenSystemA.interceptor resv D T L R st d lb lib fk lo B ra sp tp fc m ltac:(lia) pre)
    as (_ & image & stack & _).
  assert (innerfp:N.nrl_fpA R 208 top) by (split;[exact image|eapply rng_sub;[exact stack|unfold top,SP;lia|unfold top,SP;lia]]).
  pose proof pre as [(heap & _ & _ & _ & _ & _ & _ & _ & _ & _ & runtime & _) _].
  pose proof (C.gzc_rt_shbase_lawA m runtime) as base.
  pose proof (proj2 (GzReadM.gz_rhinv_want g (proj1 ((proj1 (proj2 (proj1 hand))) mode)))) as capacity.
  eapply evtF_mono;[eapply GzipReadSmallCopyA.serious with (lo:=lo)(err:=gz_err g)(sz:=gz_size g);first [eassumption|unfold len;lia|left;unfold top,SP in *;lia]|].
  intros ms (mf & -> & changes & wm & mi & stk).
  assert (keep:forall a cs,0<=a -> a+Z.of_nat (cells_size cs)<=ATOP -> rw_cells psegsAS m a cs -> rw_cells psegsAS mf a cs).
  { intros a cs low upper bytes. eapply rw_cells_transport;[exact bytes|exact changes|exact wm|].
    cbn [disjoint_from]. unfold top,SP in *;intuition lia. }
  assert (below:io+n<=ATOP).
  { assert (io+32768<=AddrAS.img_hi) by (apply Z.leb_le;reflexivity);lia. }
  assert (positive:0<=io) by (apply Z.leb_le;reflexivity).
  assert (output:GzReadSA.buf_bytesA io prior mf) by
    (apply keep;[exact positive|cbn [cells_size csize];rewrite Nat.add_0_r;unfold len in small;lia|exact prefix]).
  assert (tail:rw_cells psegsAS mf (io+count prior) [CB (Z.to_nat len) suffix]) by
    (apply keep;[lia|cbn [cells_size csize];rewrite Nat.add_0_r,Z2Nat.id by lia;unfold len;lia|exact window]).
  unfold SP;rewrite Z_to_bv_bv_unsigned. unfold Run.result;cbn [fst snd]. eapply Frame.pack.
  + eapply Frame.caller with (resv:=resv)(T:=T)(ra:=ra);first [eassumption|unfold len in *;lia|idtac].
    eapply munch_weaken;[|exact changes]. intros a away;cbn [outside] in *;unfold SP,top in *;intuition lia.
  + eapply (CharNativeRepresentationA.handle_kept m mf d lb lib fk p g hand wm).
    intros id b n' member. pose proof (AMalloc_iface.AI_block_bounds AInstanceFSA.AI_SA _ _ _ _ _ _ heap member) as (low & _ & upper).
    pose proof (AMalloc_iface.AI_block AInstanceFSA.AI_SA _ _ _ _ _ _ _ _ heap member) as (sized & _).
    change (ABase.AIMG_HI<=b) in low. change (b+n'<=ATOP) in upper.
    pose proof (@ATOP_hi rc);unfold ATOP_MAX in *. split;[lia|]. intros a inside.
    assert (range:0<=a<2^47) by (unfold ABase.AIMG_HI in low;lia).
    assert (shadow:SHB<=shadow_of a<HIGHMEM_LO)
      by (unfold shadow_of,SHB,HIGHMEM_LO;rewrite Z.shiftr_div_pow2 by lia;Z.div_mod_to_equations;lia).
    split;apply changes;rewrite wa_unsigned by (unfold SHB,HIGHMEM_LO in *;lia);
      cbn [outside];unfold top,SP,HIGHMEM_LO in *;intuition lia.
  + exact mode.
  + exact output.
  + exact (GzipReadPrefixOutputA.joined_whole mf n prior suffix ltac:(unfold len in *;lia) output tail).
  + unfold len in *;lia.
Qed.

Theorem run {rc:runConstT} resv D T n L R st lb lib fk lo B p ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
    f ff m d g prior ms :
  4368<=D -> n<=32768 -> 0<n-count prior<2*gz_size g -> (0<f)%nat ->
  gz_mode g=GZ_READ -> gz_how g=COPY -> gz_have g=0 -> gz_eof g=0 -> gz_again g=0 -> GzReadM.gz_serious g=true ->
  Run.frame_at resv D T (AddrAS.f_gz_read+848) L R st lb lib fk lo B p n ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m d g prior ms ->
  ImplA.implMDA R (lift resv (Lift.program f ff n prior g) d) st
    (Run.result D L R m d lb lib fk p g n lo B ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11) ms.
Proof.
  intros deep width small fuel mode how zero eof retry status frame.
  apply (ZliftSKitA.zliftS_idleA (ModelA.amallocD resv) ModelA.afreeD R _ ZHooksD.G0 _ (prior,g) d st).
  - destruct f as [|f];[lia|]. rewrite model by assumption. reflexivity.
  - eapply returned;first [eassumption].
Qed.
