(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D6S Require Import DS6 CalleeKits6_free DeflSlow6_1_free DeflSlow6_2_free.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import
  SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux DSLayout ZSLayout FillWinMem TreeMem BitsModel BitsModel2
  RomRead TreesRod FlushBlockModel BitsLib BuildTreeLib DeflM STower.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import
  ZIface DeflateState Trees TreeModel SendModel DeflateLz DeflateBlk Deflate LmatchModel FillWinModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import RefDeflStored2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem Frame RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import StackA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ShadowKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AFake_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import Segs6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import DS6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import DKBase6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import TreesRod6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import TreesApi6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import TrApi6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import DeflBlkApi6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import DeflBlkApi6aE.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import ZsPtrsZin0S.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import DeflKit6aE.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import ShadowE1.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import ShadowSym.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import Callee6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import CalleeF6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import CalleeFk6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import DeflKitA6aE.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import TrSmallApiF6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import DeflKitF6aE.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require CkStmtF6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require FrameA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require FrameHeapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require DeflBlkApiF6aE.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ReadBufB6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ReadBufB6aW.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require DStA6a_1E.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require DStA6a_XE.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require DStA6a_YE.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.FPState}.
Section YW. Context {rc : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.RunConst.runConstT}.
Variable AHEAPa : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.alayout -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.astate -> list OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablock -> (word -> option byte) -> Prop.
Variable CI : list (Z * Z).
Hypothesis HFRAME : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.FrameHeapA.aheap_frame_a AHEAPa CI.
Hypothesis TFBITS : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.TrSmallApiF6a.tr_flush_bits_run6aF.
Hypothesis AMEMCPY : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.CalleeFk6a.asan_memcpy_run6aFk.
Hypothesis ADLERF : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.CkStmtF6a.adler32_run6aF.
Hypothesis CRCF : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.CkStmtF6a.crc32_run6aF.
Definition DSTORED_SAFEA (ds : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.deflate_state) (flush : Z) : Prop :=
  5 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.ds_pending_buf_size ds < 2 ^ 31 /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.DStA6a_XE.SPREA ds flush.
Theorem deflate_stored_run6aF_ok : forall ROM,
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.DeflBlkApiF6aE.lz_contract6aFE AHEAPa ROM OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_deflate_stored OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.DStA6a_1E.DSTORED_FRAME6a OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateBlk.deflate_stored DSTORED_SAFEA.
Proof using ADLERF AMEMCPY CRCF HFRAME TFBITS.
  intros ROM RNG L st LB mem S p zp ds flush ra sp regs _ _ HA0 HF (HPBS & HSP) _ _ _ HHEAP _ _ HATOP _ _ HLIVE
         _ _ _ _ _ P10 P11 P2 P1.
  pose proof (DStA6a_YE.ck_tabs_of_imgshA RNG (dkf_imgsh _ _ _ _ _ _ _ HF)) as HTABF.
  pose proof (ReadBufB6aW.read_buf_run6aF_ok AMEMCPY ADLERF CRCF) as RBR.
  pose proof (dka_af _ _ _ _ _ _ _ _ _ _ _ HA0) as HAF0.
  pose proof (dka_al _ _ _ _ _ _ _ _ _ _ _ HA0) as (Hs16 & _ & _).
  pose proof (dka_hi _ _ _ _ _ _ _ _ _ _ _ HA0) as HHI.
  assert (HA : DKHA ROM mem S p zp ds flush ra sp DStA6a_1E.DSTORED_FRAME6a DStA6a_1E.DSTORED_FR6a)
    by (apply DStA6a_YE.dkha_widenA; [exact HA0 | unfold DStA6a_1E.DSTORED_FR6a, DStA6a_1E.DSTORED_FRAME6a; lia | reflexivity]).
  destruct (DStA6a_XE.deflate_stored_runA ROM mem S p zp ds flush ra sp RNG HA HF HPBS TFBITS AMEMCPY HTABF RBR
              regs HSP P10 P11 P2 P1) as (R & M & m1' & Hms & HDI & HAF & HSR & H10 & H2 & Hfr).
  set (XF := fst (deflate_stored ds flush)) in *.
  pose proof HDI as (_ & (_ & _ & _ & _ & _ & _ & _ & (_ & _ & _ & _ & Eout & Hao & _)) & _).
  destruct (DStA6a_XE.DI_fin_stA ROM mem S p zp ds sp m1' M XF (Z.of_nat (length (cs_out_rev (ds_strm XF)))) HDI HSR
              (Z.le_refl _)) as (HZR & HagO & Hrod & HROM & Hgr & Hlzk).
  assert (NG : forall x, in_franges (ZRFo DStA6a_1E.DSTORED_FRAME6a S sp p zp ds (Z.of_nat (length (cs_out_rev (ds_strm XF))))) x ->
                         x < SHB \/ HIGHMEM_LO <= x).
  { intros x Hx. pose proof (DeflKitA6aE.regions_amem _ _ _ _ _ _ _ _ _ _ _ HA0) as (A0 & A1 & A2 & A3 & A4 & A5 & A6 & A7).
    unfold ZRFo in Hx. cbn [in_franges] in Hx. unfold amem_rng, SHB, HIGHMEM_LO, ds6_SIZE, zsl_SIZE in *.
    destruct Hx as [Hx|[Hx|[Hx|[Hx|[Hx|[Hx|[Hx|[Hx|[]]]]]]]]];
      [clear - Hx A0 | clear - Hx A1 | clear - Hx A2 | clear - Hx A3 | clear - Hx A4 | clear - Hx A5 | clear - Hx A6
      | clear - Hx A7 Eout Hao]; lia. }
  assert (HZ0 : shz0 s6a_segs mem (sp - DStA6a_1E.DSTORED_FR6a) DStA6a_1E.DSTORED_FR6a).
  { pose proof HAF0 as (_ & _ & _ & _ & _ & _ & _ & _ & A9 & _). unfold StackA.stk_shz0 in A9.
    eapply DeflKitA6aE.shz0_sub; [exact A9 | ..]; unfold DStA6a_1E.DSTORED_FR6a, DStA6a_1E.DSTORED_FRAME6a, HIGHMEM_LO in *; lia. }
  assert (HZM : shz0 s6a_segs M (sp - DStA6a_1E.DSTORED_FR6a) DStA6a_1E.DSTORED_FR6a).
  { eapply ShadowE1.shz0_agree; [exact HagO | | exact HZ0].
    apply DeflKitA6aE.nogap_apart_shadow; [exact NG | ..];
      unfold DStA6a_1E.DSTORED_FR6a, DStA6a_1E.DSTORED_FRAME6a, HIGHMEM_LO in *; lia. }
  assert (HAFM : AF6a S p zp ds sp DStA6a_1E.DSTORED_FRAME6a 0 M).
  { apply (DStA6a_YE.af_unwidenA S p zp ds sp DStA6a_1E.DSTORED_FRAME6a DStA6a_1E.DSTORED_FR6a M HAF HZM);
      unfold DStA6a_1E.DSTORED_FR6a, DStA6a_1E.DSTORED_FRAME6a, HIGHMEM_LO in *;
      [lia | Z.div_mod_to_equations; lia | Z.div_mod_to_equations; lia | lia | lia]. }
  assert (HHEAP' : AHEAPa L RNG st LB M).
  { apply (HFRAME L RNG st LB mem M
             (DStA6a_YE.lz_ivlsA (ZRFo DStA6a_1E.DSTORED_FRAME6a S sp p zp ds (Z.of_nat (length (cs_out_rev (ds_strm XF)))))) HHEAP).
    - exact (DStA6a_YE.munch_of_agreeA _ _ _ HagO).
    - exact (ShadowKitA.wmono_grow s6a_segs mem M Hgr).
    - apply (DStA6a_YE.forall_ivlsA (AMalloc_iface.aclient_range CI LB (RunConst.ATOP + 4096))).
      apply (DStA6a_YE.lz_client_rngA CI); [exact HATOP | lia | lia | exact HLIVE]. }
  exists R, M.
  replace (zw AddrAUS.f_deflate_stored) with ((waddr! AddrAUS.f_deflate_stored) : word) by (apply bv_eq; reflexivity).
  split; [exact Hms|]. split; [exact HZR|]. split; [exact HAFM|]. split; [exact H10|]. split; [exact H2|].
  split; [exact Hfr|].
  split; [eapply agree_out_weaken; [exact HagO | intros x Hx; apply DStA6a_YE.in_franges_appY; left; exact Hx]|].
  split; [exact Hrod|]. split; [exact HROM|]. split; [exact Hgr|]. split; [exact Hlzk|]. split; [exact HHEAP'|].
  exact (DStA6a_YE.keep_of_agreeY _ LB mem M HagO).
Qed.
End YW.
End FXG.
