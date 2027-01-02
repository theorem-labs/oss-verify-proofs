(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import SerializerFrameContextAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU SAUSpInv SAUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require ShzHeapA AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowWrA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LibRepA A_minvA A_zallocA ShadowKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require CalleeF6a Callee6a Segs6a RtCellsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require Import ZdStmtA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require ZdRepA ZdDeflRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_irwStmt ZiRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require StreamViewAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanEmbed AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_serU32A.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
Import ListNotations.
Open Scope Z_scope.
Unset Lia Cache.
#[local] Abbreviation ablk3 := (AsanCtrl.aptr * Z * Z)%type.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_uwbodyFS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require StreamLocalsAU StreamAccessAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require GlobShzA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ShzArithA.
Section Output.
Context {rc:runConstT}.
Lemma local_slice RNG m f k v : 0<f -> f mod 64=0 -> ABase.ablk f (f+512) ->
 rng RNG f 512 -> rng RNG (shadow_of f) 64 -> wr_at psegsAUS m (shadow_of f) 64 ->
 0<=k<64 -> StreamLocalsAU.asan_cell f m k v -> A_irwStmt.slice_okIA RNG m (f+8*k) 4.
Proof.
 intros F0P F64 ABK RFB RSF WR K [_ SH].
 pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
 assert (BY:bytes_at psegsAUS m (shadow_of f+k) [Z_to_bv 8 4]) by exact (rw_cells_bytes_at _ _ _ _ SH).
    unfold A_irwStmt.slice_okIA. intros P n Q1 Q2 Q3.
    assert (SHP : shadow_of P = shadow_of f + k)
      by (rewrite !ShzArithA.shadow_of_div; clear - Q1 Q2 Q3 K F64 F0P; Z.div_mod_to_equations; lia).
    assert (N1 : nshz P n = 1%nat).
    { unfold nshz. replace (Z.shiftr (P + n - 1) 3 - Z.shiftr P 3 + 1) with 1; [reflexivity|].
      rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. clear - Q1 Q2 Q3 K F64 F0P. Z.div_mod_to_equations. lia. }
    split.
    { exists 4. split.
      - right. split; [lia|]. clear - Q1 Q2 Q3 K F64 F0P. Z.div_mod_to_equations. lia.
      - unfold shz_bytes. rewrite N1, SHP. cbn [Nat.pred repeat app]. exact BY. }
    split.
    { unfold Callee6a.asan_win. split.
      { unfold amem_rng. unfold ABase.ablk,
          ABase.AIMG_HI, ABase.KLS in ABK.
        unfold HIGHMEM_LO, SHB. lia. }
      split; [lia|].
      exists f, (f + 512).
      split; [clear - F64; Z.div_mod_to_equations; lia|]. split; [clear - F64; Z.div_mod_to_equations; lia|].
      split; [lia|]. split; [lia|].
      unfold ShadowWrA.shw.
      change Segs6a.s6a_segs with psegsAUS.
      replace (Z.of_nat (nshz f (f+512-f))) with 64 by (rewrite ShzArithA.nshz_val by lia; Z.div_mod_to_equations; lia). exact WR. }
    split; [eapply rng_sub; [exact RFB| lia| lia]|].
    unfold CalleeF6a.win_shad_rng, AsanEmbed.shad,
      AsanEmbed.ASHOFF.
    rewrite ShzArithA.shadow_of_div in RSF. unfold SHB in RSF.
    rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
    eapply rng_sub; [exact RSF| |]; clear - Q1 Q2 Q3 K F64 F0P; Z.div_mod_to_equations; lia.
  Qed.


  Lemma dictionary_slice : forall (RNG : footprint) (m : mem),
    shz psegsAUS m AddrAUS.d_ser_win 32768 ->
    ShadowWrA.shw psegsAUS m ArmStmtSAU.A_DSLC_LO
      (ArmStmtSAU.A_DSLC_HI - ArmStmtSAU.A_DSLC_LO) ->
    rng RNG AddrAUS.img_lo
      (AddrAUS.img_hi - AddrAUS.img_lo) ->
    rng RNG (shadow_of AddrAUS.img_lo)
      (shadow_of AddrAUS.img_hi - shadow_of AddrAUS.img_lo) ->
    A_irwStmt.slice_okIA RNG m AddrAUS.d_ser_win 32768.
  Proof.
    intros RNG m SWZ SHW RIMG RISH P n Q1 Q2 Q3. split.
    { eapply A_uwbodyFS.shz_sub; [exact SWZ| lia| lia| lia| lia]. }
    split.
    { unfold Callee6a.asan_win. split; [unfold amem_rng, SHB; lia|].
      split; [lia|]. exists (64 * (P / 64)), (64 * ((P + n + 63) / 64)).
      split; [clear; Z.div_mod_to_equations; lia|]. split; [clear; Z.div_mod_to_equations; lia|].
      split; [clear - Q1 Q2 Q3; Z.div_mod_to_equations; lia|]. split; [clear - Q1 Q2 Q3; Z.div_mod_to_equations; lia|].
      change Segs6a.s6a_segs with psegsAUS.
      eapply ShadowKitA.shw_sub; [| | | | | exact SHW];
        unfold ArmStmtSAU.A_DSLC_LO, ArmStmtSAU.A_DSLC_HI;
        clear - Q1 Q2 Q3; Z.div_mod_to_equations; lia. }
    split; [eapply rng_sub; [exact RIMG| lia| lia]|].
    unfold CalleeF6a.win_shad_rng, AsanEmbed.shad,
      AsanEmbed.ASHOFF.
    pose proof RISH as RISH'. rewrite !ShzArithA.shadow_of_div in RISH'. unfold SHB in RISH'.
    rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
    eapply rng_sub; [exact RISH'| |]; clear - Q1 Q2 Q3; Z.div_mod_to_equations; lia.
  Qed.

Lemma table_dictionary m : GlobShzA.glob_shz_tabA m -> shz psegsAUS m AddrAUS.d_ser_win 32768.
Proof. intro H;eapply (proj1 (GlobShzA.glob_okA m AddrAUS.d_ser_win 32768 H _ _)).
Unshelve.
- unfold GlobShzA.ASAN_GLOBALS_A. repeat first [left; reflexivity|right].
- unfold GlobShzA.relro_globA;lia.
Qed.
Lemma separated AI F R st m f pv LA LBL blocks ids :
 AMalloc_iface.AHEAP AI (ac_L F) R st (fb f::A_minvA.LBa F LA LBL) m ->
 StreamViewAU.obj_block (A_minvA.LBa F LA LBL) pv -> forall a,
 (AddrAUS.d_ser_win<=a<AddrAUS.d_ser_win+32768 \/ f<=a<f+512) ->
 ~ LibRepA.fp_strmA pv a /\ ~ LibRepA.fp_blksA (LibRepA.bmapA blocks LBL) ids a.
Proof.
 intros HEAP (id & addr & n & B & P0 & PE) a RA.
 set (BL:=fb f::A_minvA.LBa F LA LBL) in *.
 assert (D:forall id b n, In (ABase.mkABlock (ABase.ABHeap id) b n) BL -> ~(b<=a<b+n)).
 { intros id' b k HB.
   pose proof (AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ (fb f) _ HEAP ltac:(left;reflexivity) HB ltac:(discriminate)) as DIS.
   pose proof (AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ HEAP HB) as (IMG & _).
   change (AddrAUS.img_hi<=b) in IMG. change (f+512<=b \/ b+k<=f) in DIS. lia. }
 split.
 - unfold LibRepA.fp_strmA. pose proof (D _ _ _ (or_intror B));lia.
 - intros (v & [[bid b] k] & _ & V & BND). apply (D bid b k).
   + apply (StreamAccessAU.callbacks F f LA LBL blocks v (bid,b,k) V).
   + exact BND.
Qed.
End Output.
