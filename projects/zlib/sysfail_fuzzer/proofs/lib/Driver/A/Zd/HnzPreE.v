(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface DeflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ShadowA StackA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require MemRel DSLayout ZSLayout FillWinMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ABase AMalloc_iface AFake_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require ZRepA ShadowWrA RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require LibRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zd Require ZdRepA ZdStmtA ZdDeflRepA ZdRepLawsA ZdDeflW4A ZdDeflW4KitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zd Require ZdLiftKit2A.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zc Require ZcDeflStmtA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require ArmStmtSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D6S Require DS6 DeflSlow6_1_free DeflBlkApi6_free.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Segs6a DS6a DKBase6a DeflBlkApi6a DeflKit6a DeflKitA6a DeflKitF6a DeflBlkApiF6a DeflApiF6a DeflPremA TreesApiF6a RtCellsA CalleeF6a FrameA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AUB21 Require Ck6aStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require Hoare.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation K := ZcDeflStmtA.DEFL_STACK_A.
Local Notation ablk3 := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr * Z * Z)%type.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zd Require HnzKitInputA ZdDeflW4PreA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require DeflBlkApi6aE DeflKit6aE DeflKitA6aE DeflKitF6aE DeflApiF6aE DeflBlkApiF6aE.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZsPtrsZin0S.

Section Pre.
Context {rc : runConstT}.
Variable AI : AMalloc_iface.AMallocIface.
Definition hnz_runpre (RNG : footprint) (L : ABase.alayout) (LBk : list ABase.ablock) (m : mem) (S : Z)
    (p : DSLayout.ds_ptrs) (zp : ZSLayout.zs_ptrs) (X0 : deflate_state) (flush : Z) (ra : word) (sp : Z) : Prop :=
  DeflKitA6aE.DKHA ZdLiftKit2A.ROMA m S p zp X0 flush ra sp K 0
  /\ DeflKitF6aE.DKF RNG K S sp p zp X0
  /\ DeflApiF6aE.DPTRSA S p (ZsPtrsZin0S.zin0 zp)
  /\ DeflBlkApiF6aE.lz_apart_fake L LBk S p zp X0
  /\ DeflBlkApiF6aE.lz_live LBk S p zp X0
  /\ DeflApiF6aE.fakeA S p zp X0 sp K L LBk
  /\ DeflKitA6aE.rwin m (DSLayout.p_head p) (2 * ds_hash_size X0)
  /\ DeflKitA6aE.rwin m S DSLayout.dsl_SIZE
  /\ rng RNG (shadow_of (sp - K)) (Z.of_nat (nshz (sp - K) K)).

Lemma hnz_pre : forall za zf hdr L RNG st LBk (m : mem) (BL : N -> option ablk3) HA pv z ds S p gh
    (inb : list Z) inp outp out_cap resv ma flush (ra : word) lo sp (junk : list byte),
  ZdRepA.srep_defA_at_hz za zf hdr m BL HA pv z ds S p gh -> 0 <= hdr -> 0 < za < 2^64 -> 0 < zf < 2^64 ->
  FillWinMem.zst Segs6a.s6a_segs AddrAS.d_static_l_desc AddrAS.d_static_d_desc AddrAS.d_static_bl_desc m S p
    (ZdDeflRepA.zp_ofA inp outp resv za zf ma) (set_strm (set_gzhead ds gh) (cstrm_of_call (mkZCall inb out_cap z))) ->
  ZdRepA.zmsg_defA (zs_msg z) ma ->
  DeflSlow6_1_free.DWF (set_strm (set_gzhead ds gh) (cstrm_of_call (mkZCall inb out_cap z))) ->
  (forall b blk, In b (LibRepA.def_blksA ds) -> BL b = Some blk -> In (ArmStmtSA.to_ablock blk) LBk) ->
  (exists b, In b LBk /\ ABase.ab_addr b <= pv /\ pv + 112 <= ABase.ab_addr b + ABase.ab_size b) ->
  AMalloc_iface.AHEAP AI L RNG st LBk m ->
  (forall b, In b LBk -> ABase.ablk (ABase.ab_addr b) (ABase.ab_addr b + ABase.ab_size b)) ->
  amem_rng (ABase.al_fake L) AFake_iface.FAKESZ -> ABase.al_fake L mod 8 = 0 ->
  Mem.mem_inv psegsAS m -> RtCellsA.rt_cellsA m ->
  stk psegsAS m lo sp -> ATOP + 4096 <= lo -> lo + K <= sp -> sp <= ABase.al_top L -> sp mod 16 = 0 ->
  stk_shz0 psegsAS m sp K -> bv_unsigned ra mod 2 = 0 -> Ck6aStmt.ck_tabs_shz0 m ->
  Forall (fun r => fst r + snd r <= lo \/ sp <= fst r) (ZcDeflStmtA.strm_rngsA BL pv ds) ->
  rw_cells psegsAS m outp [CB (Z.to_nat out_cap) junk] -> 0 <= out_cap < 2^31 -> 0 <= inp < 2^64 -> 0 < outp ->
  AddrAS.img_hi <= outp -> inb = [] -> outp + out_cap <= 2^47 ->
  (sp <= outp - 1 \/ outp + out_cap <= lo) ->
  (forall a, outp - 1 <= a < outp + out_cap ->
     ~ MemRel.in_franges (ZcDeflStmtA.strm_rngsA BL pv ds) a) ->
  (forall a, outp - 1 <= a < outp + out_cap -> ~ MemRel.in_franges (FrameA.fake_out L) a) ->
  (0 < out_cap -> ZdStmtA.slice_okA RNG m outp out_cap) ->
  DeflKitA6a.rwin m outp out_cap -> CalleeF6a.win_shad_rng RNG outp out_cap -> rng RNG outp out_cap ->
  ZdStmtA.slice_okA RNG m pv 112 ->
  (out_cap = 0 \/ exists b, In b LBk /\ ABase.ab_addr b <= outp /\ outp + out_cap <= ABase.ab_addr b + ABase.ab_size b) ->
  Forall (fun r => fst r + snd r <= ABase.al_fake L \/ ABase.al_fake L + AFake_iface.FAKESZ <= fst r)
         (ZdDeflW4A.blk_rngsA BL ds) ->
  DeflBlkApiF6a.fake_okA L LBk (pv, 112) ->
  rng RNG lo (ABase.al_top L - lo) -> rng RNG (shadow_of lo) (shadow_of (ABase.al_top L) - shadow_of lo) ->
  rng RNG AddrAS.img_lo (AddrAS.img_hi - AddrAS.img_lo) ->
  rng RNG (shadow_of AddrAS.img_lo) (shadow_of AddrAS.img_hi - shadow_of AddrAS.img_lo) ->
  0 <= flush <= 5 ->
  hnz_runpre RNG L LBk m S p (ZdDeflW4A.zp_ofB inp outp resv za zf (zs_msg z) ma)
    (set_strm (set_gzhead ds gh) (cstrm_of_call (mkZCall inb out_cap z))) flush ra sp.
Proof.
  intros za zf hdr L RNG st LBk m BL HA pv z ds S p gh inb inp outp out_cap resv ma flush ra lo sp junk
    SA H0 ZA ZF ZT EMA WF LBK PVB HP LBA FAM FA8 MI RTC STK LO LOK SPT SP16 SSH RA2 CKT SAP
    OUT OC WORD O0 OIMG EMPTY O47 OSP OAP OFK OSL ORW OWS ORG PSL OLV FKB FKV RSTK RSSH RIMG RIMS FL.
  set (X := set_strm (set_gzhead ds gh) (cstrm_of_call (mkZCall inb out_cap z))) in *.
  set (zp := ZdDeflW4A.zp_ofB inp outp resv za zf (zs_msg z) ma).
  set (zp0 := ZdDeflW4A.zp_ofB 0 outp resv za zf (zs_msg z) ma).
  pose proof (@RunConst.ATOP_range rc) as AR.
  assert (LEN : zlength inb = 0) by (rewrite EMPTY; reflexivity).
  assert (ALEN : arr_len (cs_input (ds_strm X)) = 0) by (unfold X; rewrite EMPTY; reflexivity).
  assert (I0 : 0 <= (0:Z)) by reflexivity.
  assert (I47 : 0 + zlength inb <= 2^47) by (rewrite LEN; clear; lia).
  assert (ISP : sp <= 0 - 1 \/ 0 + zlength inb <= lo).
  { right. unfold RunConst.ATOP_MIN in AR. clear - AR LO LEN. lia. }
  assert (AP : forall a, outp - 1 <= a < outp + out_cap ->
      ~ MemRel.in_franges (ZcDeflStmtA.strm_rngsA BL pv ds) a /\ ~ (0 - 1 <= a < 0 + zlength inb)).
  { intros a A. split; [exact (OAP a A)|]. clear - O0 LEN A. lia. }
  assert (ISL : 0 < zlength inb -> ZdStmtA.slice_okA RNG m 0 (zlength inb)) by (clear - LEN; lia).
  assert (INB : (0 = 0 /\ zlength inb = 0)
  \/ (0 < 0 /\ AddrAS.img_hi <= 0 - 1
      /\ (forall a, 0 - 1 <= a < 0 + zlength inb -> ~ MemRel.in_franges (ZcDeflStmtA.strm_rngsA BL pv ds) a)
      /\ (forall a, 0 - 1 <= a < 0 + zlength inb -> ~ MemRel.in_franges (FrameA.fake_out L) a)
      /\ DeflKitA6a.rwin m 0 (zlength inb) /\ CalleeF6a.win_shad_rng RNG 0 (zlength inb)
      /\ rng RNG 0 (zlength inb))) by (left; split; [reflexivity|exact LEN]).
  assert (GEO : DeflBlkApi6a.ZRH6a K m S sp p zp0 X).
  { unfold zp0, X. eapply ZdDeflW4PreA.pre_zrh; eassumption. }
  assert (MEM : DeflBlkApi6a.ZR6a m S p zp X).
  { unfold zp, X. eapply ZdDeflW4PreA.pre_zr; eassumption. }
  assert (AF : DeflKitA6a.AF6a S p zp0 X sp K 0 m).
  { unfold zp0, X. eapply ZdDeflW4PreA.pre_af; eassumption. }
  assert (DF : DeflKitF6a.DKF RNG K S sp p zp0 X).
  { unfold zp0, X. eapply ZdDeflW4PreA.pre_dkf; eassumption. }
  assert (DP : DeflApiF6a.DPTRSA S p zp0).
  { unfold zp0. eapply ZdDeflW4PreA.pre_dptrs; eassumption. }
  assert (FAKE : DeflBlkApiF6a.lz_apart_fake L LBk S p zp0 X /\ DeflApiF6a.fakeA S p zp0 X sp K L LBk).
  { unfold zp0, X. eapply ZdDeflW4PreA.pre_fake; eassumption. }
  assert (LIVE : DeflBlkApiF6a.lz_live LBk S p zp0 X).
  { unfold zp0, X. eapply ZdDeflW4PreA.pre_live; eassumption. }
  assert (RW : DeflKitA6a.rwin m (DSLayout.p_head p) (2 * ds_hash_size X) /\ DeflKitA6a.rwin m S DSLayout.dsl_SIZE).
  { unfold X. eapply ZdDeflW4PreA.pre_rwin; eassumption. }
  pose proof (ZdDeflW4PreA.pre_layout AI L RNG st LBk m HP) as (_ & _ & TOP & AMIN).
  unfold hnz_runpre.
  split.
  - apply HnzKitInputA.hnz_heap_input; try assumption.
    + exact (Hoare.ret_ok_even ra RA2).
    + exact ZdLiftKit2A.rom_localA.
    + unfold ZcDeflStmtA.DEFL_STACK_A, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.GzStackDepthsSA.DEFL_STACK_SA. clear; lia.
    + split; [exact SP16|]. split; reflexivity.
    + unfold ZcDeflStmtA.DEFL_STACK_A, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.GzStackDepthsSA.DEFL_STACK_SA. clear; lia.
    + clear - LO LOK AMIN SPT TOP. unfold RunConst.ATOP_MIN, HIGHMEM_LO in *. lia.
  - split; [exact (HnzKitInputA.hnz_footprint_input RNG K S sp p zp X ALEN DF)|].
    split; [destruct DP; constructor; assumption|].
    destruct FAKE as [LAF FK]. split; [exact LAF|]. split; [exact LIVE|]. split; [exact FK|].
    destruct RW as [WH WS]. split; [exact WH|]. split; [exact WS|].
    eapply ZdDeflW4PreA.pre_shrng; eassumption.
Qed.

End Pre.
