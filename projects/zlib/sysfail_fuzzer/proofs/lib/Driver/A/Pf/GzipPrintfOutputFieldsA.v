(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst SysStep FP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem Cells MState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Frame CellBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Monad AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF Shadow.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState DslZlibS ZHooksS GzPrintf_m GzWrite_m GzWriteRun GzWokC.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require LibBlkMapA GzStateBlkA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzqRepCellsP GzVacatePf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ABase AImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS DASImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ShadowA LayoutA GzHandleSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require ImplA RtCellsA Callee6a CalleeF6a AsanMemset6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzCallA GzStateA GzEntryKitA GzDpostSeqA ZliftSKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzWriteSA GzWriteDSA GzStackDepthsSA GzVacateSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require F_memmoveWA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzVacateWalkA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzErrorS StrError.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateRebuildP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require ZliftThenA GzStateKeepA GzStateRebuildA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzDirectPfSA.
From stdpp Require base.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation psegsAS := DASImg.psegsAS.
#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation astateA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.astate.
#[local] Abbreviation PStateA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.PStateA.
#[local] Abbreviation footprint := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint.
#[local] Abbreviation rng := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng.
#[local] Abbreviation alayout := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.alayout.
#[local] Abbreviation ablock := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablock.
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation DSA := (DState.dstate aptrA DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation chg := (GzCallA.gz_stk_chgA psegsAS).


Lemma gzv_owned0A : forall g b (s : list Z), gz_in g = Some (b, s) -> stdpp.base.NoDup (gz_blks g) ->
  forall b0, In b0 (GzStateBlkA.gz_ownedA (gz_set_in None g)) -> In b0 (GzStateBlkA.gz_ownedA g) /\ b0 <> b.
Proof.
  intros g b s Hin ND b0 Hb0.
  apply (proj1 (stdpp.base.NoDup_ListNoDup _)) in ND.
  assert (EB : gz_blks g = gz_self g :: gz_path_blk g :: b
                 :: (match gz_out g with Some (b1, _) => [b1] | None => [] end
                     ++ match gz_msg g with GzMsg b1 _ => [b1] | GzNoMsg => [] end ++ gz_strm_blks (gz_strm g))).
  { unfold gz_blks. rewrite Hin. reflexivity. }
  change (GzStateBlkA.gz_ownedA (gz_set_in None g))
    with (gz_path_blk g :: (match gz_out g with Some (b1, _) => [b1] | None => [] end
                            ++ match gz_msg g with GzMsg b1 _ => [b1] | GzNoMsg => [] end ++ gz_strm_blks (gz_strm g)))
    in Hb0.
  unfold GzStateBlkA.gz_ownedA. rewrite EB. cbn [tl].
  rewrite EB in ND.
  apply NoDup_cons_iff in ND as [_ ND1].
  apply NoDup_cons_iff in ND1 as [N2 ND2].
  apply NoDup_cons_iff in ND2 as [N3 _].
  destruct Hb0 as [E | H].
  - subst b0. split; [left; reflexivity|]. intros E. apply N2. left. symmetry. exact E.
  - split; [right; right; exact H|]. intros E. subst b0. exact (N3 H).
Qed.
Lemma gzv_shadow_belowA : forall a lo, 0 <= a < 2 ^ 47 -> 2 ^ 46 <= lo -> shadow_of a < lo.
Proof.
  intros a lo Ha Hl. unfold shadow_of, SHB. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
  Z.div_mod_to_equations. lia.
Qed.
Section Rebuild.
  Variable gz_defrep : mem -> (N -> option ablk3) -> Z -> ZIface.zstrm -> DeflateState.deflate_state -> Prop.
  Variable gz_infrep : mem -> (N -> option ablk3) -> Z -> ZIface.zstrm -> InflateState.inflate_state -> Prop.
  Hypothesis FDH : GzStateA.GZA_DEFREP_HEAP_FRAME gz_defrep.
  Hypothesis FIH : GzStateA.GZA_INFREP_HEAP_FRAME gz_infrep.
Lemma gzv_rest_newinA : forall (m m' : mem) L p g pa ma ia oa b (s s' : list Z) (z : gzptr),
    GzStateA.gzrestA gz_defrep gz_infrep m L p g pa ma ia oa -> GzStateBlkA.gz_apartA L g p ->
    Frame.wmono psegsAS m m' -> gz_in g = Some (b, s) ->
    GzStateRebuildA.gz_stw_keepA L p (gz_set_in None g) m m' ->
    GzStateA.buf_okA m' L (Some (b, s')) ia (fst (gz_in_live (gz_set_next_in z (gz_set_in (Some (b, s')) g))))
      (snd (gz_in_live (gz_set_next_in z (gz_set_in (Some (b, s')) g)))) ->
    GzStateA.gzrestA gz_defrep gz_infrep m' L p (gz_set_next_in z (gz_set_in (Some (b, s')) g)) pa ma ia oa.
  Proof.
    intros m m' L p g pa ma ia oa b s s' z (Hpb & Hpc & Hpsh & Hmsg & Hbuf & Hs) Hap WM Hin KP HNEW.
    assert (OS : forall b0, In b0 (GzStateBlkA.gz_ownedA (gz_set_in None g)) -> In b0 (GzStateBlkA.gz_ownedA g)).
    { intros b0 Hb0.
      change (GzStateBlkA.gz_ownedA (gz_set_in None g))
        with (gz_path_blk g :: (match gz_out g with Some (b1, _) => [b1] | None => [] end
                                ++ match gz_msg g with GzMsg b1 _ => [b1] | GzNoMsg => [] end
                                ++ gz_strm_blks (gz_strm g))) in Hb0.
      unfold GzStateBlkA.gz_ownedA, gz_blks. rewrite Hin. cbn [tl app].
      destruct Hb0 as [E | H]; [left; exact E | right; right; exact H]. }
    assert (AP0 : GzStateBlkA.gz_apartA L (gz_set_in None g) p)
      by (intros b0 k Hb Hk; exact (Hap b0 k (OS b0 Hb) Hk)).
    assert (R0 : GzStateA.gzrestA gz_defrep gz_infrep m L p (gz_set_in None g) pa ma ia oa).
    { split; [exact Hpb|]. split; [exact Hpc|]. split; [exact Hpsh|]. split; [exact Hmsg|]. split; [| exact Hs].
      intros HB. split; [exact I | exact (proj2 (Hbuf HB))]. }
    destruct (GzStateRebuildA.gzrestA_munch_fp gz_defrep gz_infrep m m' L p (gz_set_in None g) pa ma ia oa FDH FIH R0 AP0
                WM KP) as (R1 & R2 & R3 & R4 & R5 & R6).
    split; [exact R1|]. split; [exact R2|]. split; [exact R3|]. split; [exact R4|]. split; [| exact R6].
    intros HB. split; [exact HNEW | exact (proj2 (R5 HB))].
  Qed.
End Rebuild.
