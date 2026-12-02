(*                         (the stored re-walk on Both): deflate_stored against the block functions' contract
   DeflBlkApiF6a.lz_contract6aF, the whole-Y theorem of the ASan text (       's D6A/DStA6a_Y, 1.4 edition) on the
   Both walk: the caller's kit at FR = 0 widened to the 240-byte frame's view (DStA6a_Y.dkha_widenA), the whole function
   at that view (DStA6a_X.deflate_stored_runA: read_buf and flush_pending are CALLS on Both), its post facts
   (DStA6a_X.DI_fin_stA), the frame's shadow given back at exit (DStA6a_Y.af_unwidenA), and the heap kept by a frame
   argument over the write set ZRFo (FrameHeapA.aheap_frame_a, a Section hypothesis). The helpers are the laid
   Both/D6A/DStA6a_Y's. The statement is the ASan one word for word: read_buf's contract is not a premise, it is the
   laid ReadBufB6aW.read_buf_run6aF_ok over the same three callee premises (AMEMCPY, ADLERF, CRCF). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S Require Import DS6 CalleeKits6_free DeflSlow6_1_free DeflSlow6_2_free.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import
  SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux DSLayout ZSLayout FillWinMem TreeMem BitsModel BitsModel2
  RomRead TreesRod FlushBlockModel BitsLib BuildTreeLib DeflM STower.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import
  ZIface DeflateState Trees TreeModel SendModel DeflateLz DeflateBlk Deflate LmatchModel FillWinModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import RefDeflStored2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Mem Frame RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require ShadowKitA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AFake_iface. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DS6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DKBase6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TreesRod6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TreesApi6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TrApi6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DeflBlkApi6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DeflKit6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowE1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowSym. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Callee6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import CalleeF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import CalleeFk6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DeflKitA6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TrSmallApiF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DeflKitF6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require CkStmtF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require FrameA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require FrameHeapA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DeflBlkApiF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require ReadBufB6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require ReadBufB6aW.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DStA6a_1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DStA6a_X. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DStA6a_Y.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.
Section YW. Context {rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.runConstT}.
Variable AHEAPa : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.alayout -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.astate -> list OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablock -> (word -> option byte) -> Prop.
Variable CI : list (Z * Z).
Hypothesis HFRAME : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FrameHeapA.aheap_frame_a AHEAPa CI.
Hypothesis TFBITS : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TrSmallApiF6a.tr_flush_bits_run6aF.
Hypothesis AMEMCPY : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.CalleeFk6a.asan_memcpy_run6aFk.
Hypothesis ADLERF : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.CkStmtF6a.adler32_run6aF.
Hypothesis CRCF : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.CkStmtF6a.crc32_run6aF.

(** * deflate_stored's model obligations: the pending buffer's size and the walk's model facts (U's SPRE) *)
Definition DSTORED_SAFEA (ds : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.deflate_state) (flush : Z) : Prop :=
  5 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_pending_buf_size ds < 2 ^ 31 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DStA6a_X.SPREA ds flush.

Theorem deflate_stored_run6aF_ok : forall ROM,
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflBlkApiF6a.lz_contract6aF AHEAPa ROM OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate_stored OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DStA6a_1.DSTORED_FRAME6a OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateBlk.deflate_stored DSTORED_SAFEA.
Proof using ADLERF AMEMCPY CRCF HFRAME TFBITS.
  intros ROM RNG L st LB mem S p zp ds flush ra sp regs _ _ HA0 HF (HPBS & HSP) _ _ _ HHEAP _ _ HATOP _ _ HLIVE
         _ _ _ _ _ P10 P11 P2 P1.
  pose proof (DStA6a_Y.ck_tabs_of_imgshA RNG (dkf_imgsh _ _ _ _ _ _ _ HF)) as HTABF.
  pose proof (ReadBufB6aW.read_buf_run6aF_ok AMEMCPY ADLERF CRCF) as RBR.
  pose proof (dka_af _ _ _ _ _ _ _ _ _ _ _ HA0) as HAF0.
  pose proof (dka_al _ _ _ _ _ _ _ _ _ _ _ HA0) as (Hs16 & _ & _).
  pose proof (dka_hi _ _ _ _ _ _ _ _ _ _ _ HA0) as HHI.
  assert (HA : DKHA ROM mem S p zp ds flush ra sp DStA6a_1.DSTORED_FRAME6a DStA6a_1.DSTORED_FR6a)
    by (apply DStA6a_Y.dkha_widenA; [exact HA0 | unfold DStA6a_1.DSTORED_FR6a, DStA6a_1.DSTORED_FRAME6a; lia | reflexivity]).
  destruct (DStA6a_X.deflate_stored_runA ROM mem S p zp ds flush ra sp RNG HA HF HPBS TFBITS AMEMCPY HTABF RBR
              regs HSP P10 P11 P2 P1) as (R & M & m1' & Hms & HDI & HAF & HSR & H10 & H2 & Hfr).
  set (XF := fst (deflate_stored ds flush)) in *.
  pose proof HDI as (_ & (_ & _ & _ & _ & _ & _ & _ & (_ & _ & _ & _ & Eout & Hao & _)) & _).
  destruct (DStA6a_X.DI_fin_stA ROM mem S p zp ds sp m1' M XF (Z.of_nat (length (cs_out_rev (ds_strm XF)))) HDI HSR
              (Z.le_refl _)) as (HZR & HagO & Hrod & HROM & Hgr & Hlzk).
  (* the write set ZRFo lies in LowMem / HighMem *)
  assert (NG : forall x, in_franges (ZRFo DStA6a_1.DSTORED_FRAME6a S sp p zp ds (Z.of_nat (length (cs_out_rev (ds_strm XF))))) x ->
                         x < SHB \/ HIGHMEM_LO <= x).
  { intros x Hx. pose proof (DeflKitA6a.regions_amem _ _ _ _ _ _ _ _ _ _ _ HA0) as (A0 & A1 & A2 & A3 & A4 & A5 & A6 & A7).
    unfold ZRFo in Hx. cbn [in_franges] in Hx. unfold amem_rng, SHB, HIGHMEM_LO, ds6_SIZE, zsl_SIZE in *.
    destruct Hx as [Hx|[Hx|[Hx|[Hx|[Hx|[Hx|[Hx|[Hx|[]]]]]]]]];
      [clear - Hx A0 | clear - Hx A1 | clear - Hx A2 | clear - Hx A3 | clear - Hx A4 | clear - Hx A5 | clear - Hx A6
      | clear - Hx A7 Eout Hao]; lia. }
  (* the frame's shadow: zero at entry (the caller's kit), and the run writes nothing in the shadow gap *)
  assert (HZ0 : shz0 s6a_segs mem (sp - DStA6a_1.DSTORED_FR6a) DStA6a_1.DSTORED_FR6a).
  { pose proof HAF0 as (_ & _ & _ & _ & _ & _ & _ & _ & A9 & _). unfold StackA.stk_shz0 in A9.
    eapply DeflKitA6a.shz0_sub; [exact A9 | ..]; unfold DStA6a_1.DSTORED_FR6a, DStA6a_1.DSTORED_FRAME6a, HIGHMEM_LO in *; lia. }
  assert (HZM : shz0 s6a_segs M (sp - DStA6a_1.DSTORED_FR6a) DStA6a_1.DSTORED_FR6a).
  { eapply ShadowE1.shz0_agree; [exact HagO | | exact HZ0].
    apply DeflKitA6a.nogap_apart_shadow; [exact NG | ..];
      unfold DStA6a_1.DSTORED_FR6a, DStA6a_1.DSTORED_FRAME6a, HIGHMEM_LO in *; lia. }
  assert (HAFM : AF6a S p zp ds sp DStA6a_1.DSTORED_FRAME6a 0 M).
  { apply (DStA6a_Y.af_unwidenA S p zp ds sp DStA6a_1.DSTORED_FRAME6a DStA6a_1.DSTORED_FR6a M HAF HZM);
      unfold DStA6a_1.DSTORED_FR6a, DStA6a_1.DSTORED_FRAME6a, HIGHMEM_LO in *;
      [lia | Z.div_mod_to_equations; lia | Z.div_mod_to_equations; lia | lia | lia]. }
  (* the heap: the run writes only ZRFo *)
  assert (HHEAP' : AHEAPa L RNG st LB M).
  { apply (HFRAME L RNG st LB mem M
             (DStA6a_Y.lz_ivlsA (ZRFo DStA6a_1.DSTORED_FRAME6a S sp p zp ds (Z.of_nat (length (cs_out_rev (ds_strm XF)))))) HHEAP).
    - exact (DStA6a_Y.munch_of_agreeA _ _ _ HagO).
    - exact (ShadowKitA.wmono_grow s6a_segs mem M Hgr).
    - apply (DStA6a_Y.forall_ivlsA (AMalloc_iface.aclient_range CI LB (RunConst.ATOP + 4096))).
      apply (DStA6a_Y.lz_client_rngA CI); [exact HATOP | lia | lia | exact HLIVE]. }
  exists R, M.
  replace (zw AddrAU.f_deflate_stored) with ((waddr! AddrAU.f_deflate_stored) : word) by (apply bv_eq; reflexivity).
  split; [exact Hms|]. split; [exact HZR|]. split; [exact HAFM|]. split; [exact H10|]. split; [exact H2|].
  split; [exact Hfr|].
  split; [eapply agree_out_weaken; [exact HagO | intros x Hx; apply DStA6a_Y.in_franges_appY; left; exact Hx]|].
  split; [exact Hrod|]. split; [exact HROM|]. split; [exact Hgr|]. split; [exact Hlzk|]. split; [exact HHEAP'|].
  exact (DStA6a_Y.keep_of_agreeY _ LB mem M HagO).
Qed.

End YW.
End FXG.
