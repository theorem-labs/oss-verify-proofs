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
  ZIface DeflateState Trees TreeModel SendModel DeflateLz DeflateBlk Deflate LmatchModel FillWinModel TreesTab.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem Frame RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import StackA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require ShadowWrA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AFake_iface.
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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require FrameA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require FrameHeapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require BtFrameFk6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require TreesApiF6aE.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require TreesRodA6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require DeflPremA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require LmatchApi6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require DeflBlkApiF6aE.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require DeflCallFbF6aE.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require DSlA6a_1E.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require DSlA6a_33E.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require DSlA6a_34E.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require DSlA6a_35E.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require DSlA6a_36E.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U Require DeflSlow6u_9.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.FPState}.
Lemma dkha_widenY : forall ROM mem S p zp ds flush ra sp K FR',
  DKHA ROM mem S p zp ds flush ra sp K 0 -> 0 <= FR' < K -> FR' mod 16 = 0 ->
  DKHA ROM mem S p zp ds flush ra sp K FR'.
Proof using .
  intros ROM mem S p zp ds flush ra sp K FR' [[HL Hret Hzr Hfl Hwf Hrom Hroml HK] Haf (Hs16 & HK16 & _) Hfr Hhi] HF HF16.
  destruct Haf as (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9 & A10 & A11 & A12 & A13 & A14 & A15).
  assert (HB : 0 <= sp - K) by (unfold HIGHMEM_LO in Hhi; lia).
  constructor.
  - constructor; try assumption. lia.
  - unfold AF6a. do 8 (split; [assumption|]). split.
    + unfold StackA.stk_shz0 in *. eapply DeflKitA6aE.shz0_sub; [exact A9 | lia | lia | lia | lia].
    + repeat (split; [assumption|]). assumption.
  - repeat split; assumption.
  - lia.
  - exact Hhi.
Qed.
Section Y. Context {rc : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.RunConst.runConstT}.
Lemma fakeb_ofY : forall S p zp ds sp L LB,
  AFake_iface.afake_geom L -> RunConst.ATOP + 4096 + DSlA6a_1E.DSLOW_FRAME6a <= sp ->
  DeflBlkApiF6aE.lz_apart_fake L LB S p zp ds ->
  (zp_in (zin0 zp) + arr_len (cs_input (ds_strm ds)) <= ABase.al_fake L
   \/ ABase.al_fake L + AFake_iface.FAKESZ <= zp_in (zin0 zp)) ->
  DeflCallFbF6aE.FAKEB S p zp ds sp DSlA6a_1E.DSLOW_FRAME6a L LB.
Proof using .
  intros S p zp ds sp L LB (G8 & GB & GT & _) HAT [HAP HOK] HIN.
  pose proof (ABase.ablk_lin _ _ GB) as (B1 & B2 & B3 & B4).
  unfold DeflCallFbF6aE.FAKEB. split; [|split; [|split; [|split]]].
  - clear - GB B2 B4. unfold amem_rng, ABase.ablk, SHB, HIGHMEM_LO, ABase.AIMG_HI, ABase.KLS in *.
    destruct GB as [GB|GB]; [left | right]; lia.
  - clear - G8. Z.div_mod_to_equations. lia.
  - clear - B1. unfold IMG6A_HI, ABase.AIMG_HI in *. lia.
  - unfold DeflBlkApiF6aE.lz_wregions_ns in HAP.
    apply Forall_cons_iff in HAP as [Q1 HAP]. apply Forall_cons_iff in HAP as [Q2 HAP].
    apply Forall_cons_iff in HAP as [Q3 HAP]. apply Forall_cons_iff in HAP as [Q4 HAP].
    apply Forall_cons_iff in HAP as [Q5 HAP]. apply Forall_cons_iff in HAP as [Q7 _]. cbn [fst snd] in Q1.
    unfold DeflBlkApiF6aE.zr_regions_ns.
    apply Forall_cons; [cbn [fst snd]; right; clear - GT HAT; lia|].
    apply Forall_cons; [cbn [fst snd]; clear - Q1; unfold ds6_SIZE, dsl_SIZE in *; lia|].
    apply Forall_cons; [exact Q2|]. apply Forall_cons; [exact Q3|]. apply Forall_cons; [exact Q4|].
    apply Forall_cons; [exact Q5|]. apply Forall_cons; [exact Q7|].
    apply Forall_cons; [exact HIN | apply Forall_nil].
  - exact HOK.
Qed.
Variable AHEAPa : ABase.alayout -> footprint -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.astate ->
                  list ABase.ablock -> (word -> option byte) -> Prop.
Variable CI : list (Z * Z).
Hypothesis HFRAME : FrameHeapA.aheap_frame_a AHEAPa CI.
Hypothesis TFBITS : tr_flush_bits_run6aF.
Hypothesis AMEMCPY : asan_memcpy_run6aFk.
Hypothesis AMEMSET : asan_memset_run6aFk.
Variable FBSAFE : deflate_state -> option Z -> Z -> Z -> Prop.
Hypothesis TFB9 : DeflCallFbF6aE.tfb_run9 AHEAPa FBSAFE.
Hypothesis LMR : LmatchApi6a.longest_match_run6aF.
Definition DSLOW_SAFEA (ds : deflate_state) (flush : Z) : Prop := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.DeflSlow6u_9.slow_safe6u FBSAFE ds flush.
Theorem deflate_slow_run6aF_ok : forall ROM,
  DeflBlkApiF6aE.lz_contract6aFE AHEAPa ROM AddrAUS.f_deflate_slow DSlA6a_1E.DSLOW_FRAME6a deflate_slow DSLOW_SAFEA.
Proof using AMEMCPY AMEMSET HFRAME LMR TFB9 TFBITS.
  intros ROM RNG L st LB mem S p zp ds flush ra sp regs SMALLOC FREL HA0 HF HSAFE HTTS HRO HSTKW HHEAP HAFR P4
         HATOP HTOP HAPF HLIVE HRWS HIN HSHS HRCA HGEOM P10 P11 P2 P1.
  pose proof (dka_af _ _ _ _ _ _ _ _ _ _ _ HA0) as HAF0.
  assert (HA : DKHA ROM mem S p zp ds flush ra sp DSlA6a_1E.DSLOW_FRAME6a DSlA6a_1E.DSLOW_FR6a)
    by (apply dkha_widenY; [exact HA0 | unfold DSlA6a_1E.DSLOW_FRAME6a, DSlA6a_1E.DSLOW_FR6a,
                      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.TreesApiF6aE.TFB_FRAME6a,
                      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.TreesApiF6aE.BT_FRAME6a; lia | reflexivity]).
  pose proof HGEOM as (_ & HABLK & _).
  pose proof (fakeb_ofY S p zp ds sp L LB HGEOM HATOP HAPF HIN) as HFK.
  pose proof (@DSlA6a_35E.fbdi_okL _ ROM mem S p zp ds flush ra sp RNG HA HF _ AHEAPa L st LB CI HFRAME HATOP HLIVE
                SMALLOC FREL AMEMSET AMEMCPY FBSAFE TFB9 HAFR HTOP HTTS HSTKW HRWS HFK HSHS HRCA HABLK) as HFB.
  pose proof (@DSlA6a_34E.lmdi_okL _ ROM mem S p zp ds flush ra sp RNG HA HF _ AHEAPa L st LB CI HFRAME HATOP HLIVE
                LMR) as HLM.
  destruct (@DSlA6a_33E.deflate_slow_runL _ ROM mem S p zp ds flush ra sp RNG HA HF _ AHEAPa L st LB CI HFRAME HATOP
              HLIVE TFBITS AMEMCPY FBSAFE HFB HLM AMEMSET regs HSAFE HHEAP HTTS HRO P4 P10 P11 P2 P1)
    as (R & mem0' & m1' & M & Hms & HLV & H10 & H2 & Hfr).
  destruct (@DSlA6a_36E.fin_postL _ ROM mem S p zp ds flush ra sp RNG HA HF _ AHEAPa L st LB CI HFRAME HATOP HLIVE
              SMALLOC FREL AMEMSET AMEMCPY FBSAFE TFB9 HAFR HTOP HTTS HSTKW HRWS HFK HSHS HRCA HABLK HAF0
              mem0' m1' M _ regs HLV)
    as (HZR & HAFM & Hag & Hrod & HROM & Hgr & Hlzk & HHP & HFKK).
  exists R, M.
  replace (zw AddrAUS.f_deflate_slow) with ((waddr! AddrAUS.f_deflate_slow) : word) by (apply bv_eq; reflexivity).
  split; [exact Hms|]. split; [exact HZR|]. split; [exact HAFM|]. split; [exact H10|]. split; [exact H2|].
  split; [exact Hfr|]. split; [exact Hag|].
  split; [exact Hrod|]. split; [exact HROM|]. split; [exact Hgr|]. split; [exact Hlzk|].
  split; [exact HHP | exact HFKK].
Qed.
End Y.
End FXG.
