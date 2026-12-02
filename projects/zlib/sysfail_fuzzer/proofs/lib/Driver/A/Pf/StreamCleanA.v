(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zd Require ZdLiftKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import SnapshotContextA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require SerializerRegionA SerializerPreparedA SerializerBodyA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require A_serKeptA A_vnvA LibRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ABase AFake_iface AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require RtCellsA RtCellsHeapA GlobShzA CalleeI6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zi Require A_uwbodyFS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS TrampSysStmtSA LibRepFullA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require TrampSysStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanEmbed.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require STower.
Import ListNotations.
Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Module G:=SerializerRegionA.
Definition original (m0 m:mem) := forall x, AddrAS.d_ser_win<=x<AddrAS.d_ser_win+32768 -> m (wz x)=m0 (wz x).
Lemma after m0 m m' ef : original m0 m -> munch ef m m' -> disjoint_from ef AddrAS.d_ser_win 32768 -> original m0 m'.
Proof.
 intros B MU DIS x X. rewrite <- (B _ X). apply MU. rewrite wa_unsigned by lia. eapply disjoint_outside;[exact DIS|exact X].
Qed.
Section Caller.
Context {rc:runConstT}.
Variables (F:actxA)(K:spconstSA)(SPE:Z)(R:footprint)(d:DS)(st:PStateA)(m0:mem)(c:vmc)(LA LBL:list (AsanCtrl.aptr*Z*Z)%type)(errv:word).
Hypotheses (CTX:spctx_okSA F K SPE)(MO:MemInvAo LR HP AI F R d st m0 c LA LBL errv).
Let LB:=LBa F LA LBL.
Lemma image a n : 0<=a -> a+n<=AddrAS.img_hi -> disjoint_from (G.base F) a n.
Proof.
 intros A N. pose proof (proj1 CTX) as (_ & LO & ROOM & _ & _ & _ & _ & _ & FK & _).
 pose proof (@ATOP_lo rc);pose proof (@ATOP_hi rc). unfold G.base,A_vnvA.vnv_entW;cbn [disjoint_from].
 unfold ABase.ablk,ABase.AIMG_HI,ABase.KLS,AFake_iface.FAKESZ,ARM_STACK_A in *. rewrite !ShzArithA.shadow_of_div in *;unfold SHB in *;repeat split;try exact I;Z.div_mod_to_equations;lia.
Qed.
Lemma entry m : A_serKeptA.ser_keepA LB (G.base F) m0 m -> original m0 m.
Proof.
 intros KP x X. apply KP;[lia|left]. eapply disjoint_outside;[exact (image AddrAS.d_ser_win 32768 ltac:(lia) ltac:(lia))|exact X].
Qed.
Lemma library fk loc sp live m : G.placement F LB fk loc sp live ->
 AMalloc_iface.AHEAP AI (ac_L F) R (psa_m st) live m -> original m0 m -> A_serKeptA.ser_keepA LB (G.dict F) m0 m -> wmono psegsAS m0 m -> LR m d (pws c) LA LBL.
Proof.
 intros PL H1 CLEAN KP WM. pose proof MO as (_ & _ & _ & CH & _ & H0 & LR0 & _).
 assert (IMG:forall a,A_DSLC_LO<=a<A_DSLC_HI -> outside (G.base F) a).
 { intros a X. pose proof (image a 1 ltac:(unfold A_DSLC_LO in X;lia) ltac:(unfold A_DSLC_HI in X;lia)) as IM.
   unfold G.base,A_vnvA.vnv_entW in *;cbn [disjoint_from outside] in *;lia. }
 assert (INCL:incl LB live) by (destruct PL as [(_ & _ & _ & ->)|(_ & _ & _ & _ & _ & _ & _ & ->)];[apply incl_refl|apply incl_tl,incl_refl]).
    assert (IN : forall b, In b LBL \/ In b (lib_arenaA LA) -> In (to_ablock b) (LBa F LA LBL)).
    { intros b B. apply In_LBa_l. apply in_or_app; right. apply in_or_app.
      destruct B; [right;assumption|left;eapply In_lib_arenaA;eassumption]. }
    apply (LibRepA.ll_frameA _ _ LibRepFullA.lib_lawsA_full m0 m d (pws c) LA LBL LR0); [|eapply arena_chain_blocks_ofA;exact CH].
    intros a A RE. split; [|exact (WM _)].
    destruct RE as [(b & H & B)|[(b & H & B)|D]].
    - apply KP; [assumption|eapply (A_serKeptA.ser_kept_blk _ _ (to_ablock b)); [apply IN;left;exact H|destruct b as [[p x] n]; exact B]].
    - apply KP; [assumption|eapply (A_serKeptA.ser_kept_blk _ _ (to_ablock b)); [apply IN;right;exact H|destruct b as [[p x] n]; exact B]].
    - destruct D as [D|(x & B & ->)].
      { destruct (Z_lt_ge_dec a AddrAS.d_ser_win) as [L|L];[|destruct (Z_lt_ge_dec a (AddrAS.d_ser_win+32768)) as [H|H]].
        2: apply CLEAN;lia.
        all: apply KP;[exact A|left;unfold G.dict;cbn [outside];split;[lia|]].
        all: apply ZdLiftKitA.outside_app_introA;[exact (IMG _ D)|];unfold G.slot,SA_TR_SER,A_DSLC_HI,A_DSLC_LO in *;
         pose proof (proj1 CTX) as (_ & LOW & ROOM & _);pose proof (@ATOP_lo rc);cbn [outside];repeat split;try exact I;unfold ARM_STACK_A in ROOM;lia. }

      assert (BB : exists p base n, In (ABase.mkABlock (ABase.ABHeap p) base n) (LBa F LA LBL) /\ base <= x < base+n).
      { destruct B as [([[p base] n] & H & B)|([[p base] n] & H & B)].
        all: exists p,base,n; split; [apply (IN (p,base,n)); tauto|exact B]. }
      clear B. destruct BB as (p & base & n & HB & B).
      pose proof (AMalloc_iface.AI_block AI _ _ _ _ _ p base n H0 HB) as (_ & (_ & _ & _ & AL) & _ & _ & Z0 & _).
      pose proof (AMalloc_iface.AI_block AI _ _ _ _ _ p base n H1 (INCL _ HB)) as (_ & _ & _ & _ & Z1 & _).
      set (g := x/8-base/8).
      assert (G0 : 0 <= g) by (unfold g; Z.div_mod_to_equations; lia).
      assert (GN : 8*g<n) by (unfold g; Z.div_mod_to_equations; lia).
      replace (shadow_of x) with (AsanEmbed.shad base+g).
      + rewrite (Z0 g G0 GN), (Z1 g G0 GN). reflexivity.
      + unfold g,AsanEmbed.shad,shadow_of,SHB,AsanEmbed.ASHOFF.
        rewrite !Z.shiftr_div_pow2 by lia. change (2^3) with 8. lia.
  Qed.
End Caller.
