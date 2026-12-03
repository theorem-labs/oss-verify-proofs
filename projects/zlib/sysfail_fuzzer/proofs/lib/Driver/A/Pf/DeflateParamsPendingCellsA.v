(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import DeflateResetContextA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require DeflateParamsBodyA DeflateParamsScopeA DeflateParamsCellsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sites Require deflatePending_siteSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require ArmLocalKitSA ArmFrameKitSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import ShzArithA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver Require FrameAlignment.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Callee6a CalleeF6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ArmStmtSA.
Import ListNotations.
Local Open Scope Z_scope.
Module Q := DeflateParamsBodyA.
Module P := DeflateParamsCellsA.
Module LK := ArmLocalKitSA.

Lemma writable FB m s :
  LK.dfk_rest2A FB 416 20 52 3 m -> P.shp FB m s ->
  Mem.wr_at psegsAS m (shadow_of FB+48) 8.
Proof.
  intros (_ & _ & _ & first & last) sh. apply P.sh_cells in sh.
  destruct first as [_ one]. destruct sh as [_ two]. destruct last as [_ three].
  change (Mem.wr_at psegsAS m (shadow_of FB) 52) in one.
  change (Mem.wr_at psegsAS m (shadow_of FB+52) 3) in two.
  replace (shadow_of FB+52+3) with (shadow_of FB+55) in three by lia.
  change (Mem.wr_at psegsAS m (shadow_of FB+55) 53) in three.
  destruct one as (lo & h1 & a). destruct two as (_ & h2 & b). destruct three as (_ & h3 & c).
  split;[lia|]. split;[lia|]. intros i hi.
  destruct (Z_lt_dec i 4) as [x|x].
  - replace (shadow_of FB+48+i) with (shadow_of FB+(48+i)) by lia. apply a;lia.
  - destruct (Z_lt_dec i 7) as [y|y].
    + replace (shadow_of FB+48+i) with (shadow_of FB+52+(i-4)) by lia. apply b;lia.
    + replace (shadow_of FB+48+i) with (shadow_of FB+55+(i-7)) by lia. apply c;lia.
Qed.

Section Output.
Context {rc:runConstT}.
Lemma cell resv F FB R d s m c sv hw p q off val :
  Q.ctx04 resv F FB sv -> DeflateParamsScopeA.frame F FB R d s m c sv hw p q ->
  416<=off<=432 -> off mod 8=0 ->
  rw_cells psegsAS m (FB+off) [C4 val] ->
  rw_cells psegsAS m (shadow_of FB+off/8) [C1 P.open_byte] ->
  deflatePending_siteSA.dpd_cellSA R m (FB+off) val.
Proof.
  intros (ok & top & fk & len & reserve) (fp & inv & h & rest & loc & sh) ol o8 raw byte.
  pose proof (FrameAlignment.A.arm_frame_aligned LR HP F FB R d s m c inv) as align.
  pose proof (LK.arm_slot_numA FB fk) as (fblo & fbhi & shlo & shhi).
  pose proof (DeflateParamsScopeA.bounds FB fk) as (fb0 & fb1 & sh0 & sh1 & apart).
  pose proof (LK.arm_slot_rngA LR HP AI F FB R d s m c 384 64 48 8 ltac:(unfold LK.slot_okA,SA_DS_LOC,SA_DS_FKN;lia) fp inv)
    as (dr & sr).
  assert (sha:shadow_of (FB+off)=shadow_of FB+off/8) by (rewrite !shadow_of_div; Z.div_mod_to_equations;lia).
  assert (low:64*((FB+off)/64)=FB+384) by (Z.div_mod_to_equations;lia).
  assert (high:64*((FB+off+4+63)/64)=FB+448) by (Z.div_mod_to_equations;lia).
  assert (slo:shadow_of (FB+384)=shadow_of FB+48) by (rewrite !shadow_of_div;Z.div_mod_to_equations;lia).
  assert (shi:shadow_of (FB+448)=shadow_of FB+56) by (rewrite !shadow_of_div;Z.div_mod_to_equations;lia).
  split;[exact raw|]. split;[Z.div_mod_to_equations;lia|]. split.
  - apply LK.shz_scope4A;try assumption;lia.
  - split.
    + unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.Callee6a.asan_win. split.
      * pose proof (@ATOP_hi rc) as hi. clear - fk ol hi. change (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablk FB (FB+1024)) in fk. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.LayoutA.amem_rng,
          OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablk,
          OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AIMG_HI,
          OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.KLS,SHB,HIGHMEM_LO in *;lia.
      * split;[lia|]. exists (FB+384),(FB+448). split;[Z.div_mod_to_equations;lia|].
        split;[Z.div_mod_to_equations;lia|]. split;[lia|]. split;[lia|].
        unfold shw. rewrite slo.
        replace (Z.of_nat (nshz (FB+384) (FB+448-(FB+384)))) with 8 by
          (unfold nshz;rewrite !Z.shiftr_div_pow2 by lia;change (2^3) with 8;Z.div_mod_to_equations;lia).
        exact (writable FB m P.open_byte rest sh).
    + split;[eapply ExecF.rng_sub;[exact dr|lia|lia]|]. split.
      * unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.CalleeF6a.win_shad_rng. rewrite low,high.
        assert (esh:forall x,AsanEmbed.shad x=shadow_of x) by
          (intro x; unfold AsanEmbed.shad,AsanEmbed.ASHOFF,shadow_of,SHB;lia).
        rewrite !esh.
        rewrite slo,shi. replace (shadow_of FB+56-(shadow_of FB+48)) with 8 by lia;exact sr.
      * rewrite sha; eapply ExecF.rng_sub;[exact sr|Z.div_mod_to_equations;lia|Z.div_mod_to_equations;lia].
Qed.
End Output.
