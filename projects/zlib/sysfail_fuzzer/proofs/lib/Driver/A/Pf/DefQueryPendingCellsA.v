(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import DeflateResetContextA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require DeflatePrimeBodyA DefQueryScopeA DefQueryPairA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sites Require deflatePending_siteSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require ArmLocalKitSA ArmFrameKitSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import ShzArithA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver Require FrameAlignment.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Callee6a CalleeF6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ArmStmtSA.
Import ListNotations.
Local Open Scope Z_scope.
Module Q := DeflatePrimeBodyA.
Module P := DefQueryPairA.
Module LK := ArmLocalKitSA.

Lemma writable FB m s start n : 0<=start -> 0<=n -> start+n<=108 ->
  LK.dfk_rest2A FB 496 20 62 3 m -> P.shp FB m s -> Mem.wr_at psegsAS m (shadow_of FB+start) n.
Proof.
  intros lower nonneg upper (_ & _ & _ & first & last) sh. apply P.sh_cells in sh.
  destruct first as [_ one]. destruct sh as [_ two]. destruct last as [_ three].
  change (Mem.wr_at psegsAS m (shadow_of FB) 62) in one.
  change (Mem.wr_at psegsAS m (shadow_of FB+62) 3) in two.
  replace (shadow_of FB+62+3) with (shadow_of FB+65) in three by lia.
  change (Mem.wr_at psegsAS m (shadow_of FB+65) 43) in three.
  destruct one as (lo & h1 & a). destruct two as (_ & h2 & b). destruct three as (_ & h3 & c).
  split;[lia|]. split;[lia|]. intros j hj. destruct (Z_lt_dec (start+j) 62).
  - replace (shadow_of FB+start+j) with (shadow_of FB+(start+j)) by lia. apply a;lia.
  - destruct (Z_lt_dec (start+j) 65).
    + replace (shadow_of FB+start+j) with (shadow_of FB+62+(start+j-62)) by lia. apply b;lia.
    + replace (shadow_of FB+start+j) with (shadow_of FB+65+(start+j-65)) by lia. apply c;lia.
Qed.
Section Output.
Context {rc:runConstT}.
Lemma cell resv F FB R d s m c sv hw p q off val :
  Q.ctx09 resv F FB sv -> DefQueryScopeA.frame F FB R d s m c sv hw p q ->
  496<=off<=512 -> off mod 8=0 ->
  rw_cells psegsAS m (FB+off) [C4 val] ->
  rw_cells psegsAS m (shadow_of FB+off/8) [C1 P.open_byte] ->
  deflatePending_siteSA.dpd_cellSA R m (FB+off) val.
Proof.
  intros (ok & top & fk & len & reserve) (fp & inv & h & rest & loc & sh) ol o8 raw byte.
  pose proof (FrameAlignment.A.arm_frame_aligned LR HP F FB R d s m c inv) as align.
  pose proof (LK.arm_slot_numA FB fk) as (fblo & fbhi & shlo & shhi).
  pose proof (DefQueryScopeA.bounds FB fk) as (fb0 & fb1 & sh0 & sh1 & apart).
  pose proof (LK.arm_slot_rngA LR HP AI F FB R d s m c 448 128 56 16 ltac:(unfold LK.slot_okA,SA_DS_LOC,SA_DS_FKN;lia) fp inv)
    as (dr & sr).
  assert (sha:shadow_of (FB+off)=shadow_of FB+off/8) by (rewrite !shadow_of_div; Z.div_mod_to_equations;lia).
  assert (slo:shadow_of (FB+448)=shadow_of FB+56) by (rewrite !shadow_of_div;Z.div_mod_to_equations;lia).
  split;[exact raw|]. split;[Z.div_mod_to_equations;lia|]. split.
  - apply LK.shz_scope4A;try assumption;lia.
  - split.
    + unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.Callee6a.asan_win. split.
      * pose proof (@ATOP_hi rc) as hi. clear - fk ol hi. change (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablk FB (FB+1024)) in fk. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.LayoutA.amem_rng,
          OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablk,
          OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AIMG_HI,
          OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.KLS,SHB,HIGHMEM_LO in *;lia.
      * split;[lia|]. exists (FB+448),(FB+576). split;[Z.div_mod_to_equations;lia|].
        split;[Z.div_mod_to_equations;lia|]. split;[lia|]. split;[lia|].
        unfold shw. rewrite slo.
        replace (Z.of_nat (nshz (FB+448) (FB+576-(FB+448)))) with 16 by
          (unfold nshz;rewrite !Z.shiftr_div_pow2 by lia;change (2^3) with 8;Z.div_mod_to_equations;lia).
        exact (writable FB m P.open_byte 56 16 ltac:(lia) ltac:(lia) ltac:(lia) rest sh).
    + split;[eapply ExecF.rng_sub;[exact dr|lia|lia]|]. split.
      * unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.CalleeF6a.win_shad_rng.
        assert (esh:forall x,AsanEmbed.shad x=shadow_of x) by
          (intro x; unfold AsanEmbed.shad,AsanEmbed.ASHOFF,shadow_of,SHB;lia).
        rewrite !esh.
        eapply ExecF.rng_sub;[exact sr| |];rewrite !shadow_of_div;Z.div_mod_to_equations;lia.
      * rewrite sha; eapply ExecF.rng_sub;[exact sr|Z.div_mod_to_equations;lia|Z.div_mod_to_equations;lia].
Qed.
End Output.
