(*            (shared C5               , rules                ):                             ,                 11-15 text                          (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*                RETARGET (   ,           ,             / the _Y texts): decscan (          , image upper bounds
   included) finds NO decimal inside either image or its shadow: nothing to name. DATA CHECK: no literal here comes from
   image contents; the one literal of 3+ digits is 4096, a stack window size. 0 replay lines. *)
(*                             (      ): over                                                            1 border Require(s) re-pointed at the twin's D17b/ texts, 2 line(s) changed; nothing else differs *)
(*                   (seat of the Both/ layer): deflate_fast on the dsl BOTH image against the block functions' contract (deflate_fast_run6aF_ok), made by                            from the ASan text D6A/DFsA6a_Y.v          (      's; its header follows): its Require sentences moved to the Both tree, nothing else. Every head's words are the ASan text's; the frame is DFsA6a_1.DFAST_FRAME6a / DFAST_FR6a by name (the both values). *)
(*                   (ASan deflate side, footprint form;           item 3, option (a)): deflate_fast against the
   block functions' contract DeflBlkApiF6a.lz_contract6aF (r5 narrow), made by                         from                                                                    
   (      's DRlA6a_Y at fast's 320-byte frame). The callees' contracts are Section hypotheses: _tr_flush_bits,
   __asan_memcpy / memset, DeflCallFbF6a.tfb_run9, LmatchApi6a.longest_match_run6aF. The caller's kit at FR = 0
   widened to deflate_fast's frame (dkha_widenF), build_tree's fake frame apart from the kit's regions (fakeb_ofF),
   the whole function at that view (DFsA6a_36.deflate_fast_runF over DFsA6a_34.fbdi_okL and pc-inflate's
   DFsA6a_24.lmdif_okF) and the post from the loop state at exit (DFsA6a_35.fin_postL). *)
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
  ZIface DeflateState Trees TreeModel SendModel DeflateLz DeflateBlk Deflate LmatchModel FillWinModel TreesTab.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Mem Frame RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require RTlsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ShadowWrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AFake_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DS6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DKBase6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TreesRod6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TreesApi6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TrApi6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DeflBlkApi6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DeflKit6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowE1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowSym. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Callee6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import CalleeF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import CalleeFk6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DeflKitA6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TrSmallApiF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DeflKitF6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require FrameA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require FrameHeapA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require BtFrameFk6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require TreesApiF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require TreesRodA6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DeflPremA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DeflBlkApiF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DeflCallFbF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require LmatchApi6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DFsA6a_1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DFsA6a_24. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DFsA6a_31. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DFsA6a_34. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DFsA6a_35. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DFsA6a_36.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require DeflFast6u_S.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

(** * The caller's kit (FR = 0) at deflate_fast's frame view (DStA6a_Y.dkha_widenA's text) *)
Lemma dkha_widenF : forall ROM mem S p zp ds flush ra sp K FR',
  DKHA ROM mem S p zp ds flush ra sp K 0 -> 0 <= FR' < K -> FR' mod 16 = 0 ->
  DKHA ROM mem S p zp ds flush ra sp K FR'.
Proof using .
  intros ROM mem S p zp ds flush ra sp K FR' [[HL Hret Hzr Hfl Hwf Hrom Hroml HK] Haf (Hs16 & HK16 & _) Hfr Hhi] HF HF16.
  destruct Haf as (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9 & A10 & A11 & A12 & A13 & A14 & A15).
  assert (HB : 0 <= sp - K) by (unfold HIGHMEM_LO in Hhi; lia).
  constructor.
  - constructor; try assumption. lia.
  - unfold AF6a. do 8 (split; [assumption|]). split.
    + unfold StackA.stk_shz0 in *. eapply DeflKitA6a.shz0_sub; [exact A9 | lia | lia | lia | lia].
    + repeat (split; [assumption|]). assumption.
  - repeat split; assumption.
  - lia.
  - exact Hhi.
Qed.

Section Y. Context {rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.runConstT}.

(** * build_tree's fake frame apart from the kit's regions (DeflCallFbF6a.FAKEB), from the fake region's geometry,
    the stack window above ATOP + 4096, r2's lz_apart_fake and the input range apart from the fake region; F4 (unit-d,
    DeflBlkApiF6a r5 narrow): the z_stream's row is fake_okA on both sides *)
Lemma fakeb_ofF : forall S p zp ds sp L LB,
  AFake_iface.afake_geom L -> RunConst.ATOP + 4096 + DFsA6a_1.DFAST_FRAME6a <= sp ->
  DeflBlkApiF6a.lz_apart_fake L LB S p zp ds ->
  (zp_in zp + arr_len (cs_input (ds_strm ds)) <= ABase.al_fake L
   \/ ABase.al_fake L + AFake_iface.FAKESZ <= zp_in zp) ->
  DeflCallFbF6a.FAKEB S p zp ds sp DFsA6a_1.DFAST_FRAME6a L LB.
Proof using .
  intros S p zp ds sp L LB (G8 & GB & GT & _) HAT [HAP HOK] HIN.
  pose proof (ABase.ablk_lin _ _ GB) as (B1 & B2 & B3 & B4).
  unfold DeflCallFbF6a.FAKEB. split; [|split; [|split; [|split]]].
  - clear - GB B2 B4. unfold amem_rng, ABase.ablk, SHB, HIGHMEM_LO, ABase.AIMG_HI, ABase.KLS in *.
    destruct GB as [GB|GB]; [left | right]; lia.
  - clear - G8. Z.div_mod_to_equations. lia.
  - clear - B1. unfold IMG6A_HI, ABase.AIMG_HI in *. lia.
  - unfold DeflBlkApiF6a.lz_wregions_ns in HAP.
    apply Forall_cons_iff in HAP as [Q1 HAP]. apply Forall_cons_iff in HAP as [Q2 HAP].
    apply Forall_cons_iff in HAP as [Q3 HAP]. apply Forall_cons_iff in HAP as [Q4 HAP].
    apply Forall_cons_iff in HAP as [Q5 HAP]. apply Forall_cons_iff in HAP as [Q7 _]. cbn [fst snd] in Q1.
    unfold DeflBlkApiF6a.zr_regions_ns.
    apply Forall_cons; [cbn [fst snd]; right; clear - GT HAT; lia|].
    apply Forall_cons; [cbn [fst snd]; clear - Q1; unfold ds6_SIZE, dsl_SIZE in *; lia|].
    apply Forall_cons; [exact Q2|]. apply Forall_cons; [exact Q3|]. apply Forall_cons; [exact Q4|].
    apply Forall_cons; [exact Q5|]. apply Forall_cons; [exact Q7|].
    apply Forall_cons; [exact HIN | apply Forall_nil].
  - exact HOK.
Qed.

(* Spec.AsanCtrl in full: the D6A callee kits' imports bring another AsanCtrl into scope *)
Variable AHEAPa : ABase.alayout -> footprint -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.astate ->
                  list ABase.ablock -> (word -> option byte) -> Prop.
Variable CI : list (Z * Z).
Hypothesis HFRAME : FrameHeapA.aheap_frame_a AHEAPa CI.
(* the callees' contracts: _tr_flush_bits, __asan_memcpy / __asan_memset (fill_window), _tr_flush_block (tfb_run9),
   longest_match *)
Hypothesis TFBITS : tr_flush_bits_run6aF.
Hypothesis AMEMCPY : asan_memcpy_run6aFk.
Hypothesis AMEMSET : asan_memset_run6aFk.
Variable FBSAFE : deflate_state -> option Z -> Z -> Z -> Prop.
Hypothesis TFB9 : DeflCallFbF6a.tfb_run9 AHEAPa FBSAFE.
(* longest_match's contract (pc-inflate's DFsA6a_24.lmdif_okF discharges the loop's LMDIF from it) *)
Hypothesis LMR : LmatchApi6a.longest_match_run6aF.

(* deflate_fast's model obligations: U's fast_safe6u (each trip's facts and the tail's) *)
Definition DFAST_SAFEA (ds : deflate_state) (flush : Z) : Prop := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.DeflFast6u_S.fast_safe6u FBSAFE ds flush.

Theorem deflate_fast_run6aF_ok : forall ROM,
  DeflBlkApiF6a.lz_contract6aF AHEAPa ROM AddrAU.f_deflate_fast DFsA6a_1.DFAST_FRAME6a deflate_fast DFAST_SAFEA.
Proof using AMEMCPY AMEMSET HFRAME LMR TFB9 TFBITS.
  intros ROM RNG L st LB mem S p zp ds flush ra sp regs SMALLOC FREL HA0 HF HSAFE HTTS HRO HSTKW HHEAP HAFR P4
         HATOP HTOP HAPF HLIVE HRWS HIN HSHS HRCA HGEOM P10 P11 P2 P1.
  pose proof (dka_af _ _ _ _ _ _ _ _ _ _ _ HA0) as HAF0.
  assert (HA : DKHA ROM mem S p zp ds flush ra sp DFsA6a_1.DFAST_FRAME6a DFsA6a_1.DFAST_FR6a)
    by (apply dkha_widenF; [exact HA0 | unfold DFsA6a_1.DFAST_FRAME6a, DFsA6a_1.DFAST_FR6a, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TreesApiF6a.TFB_FRAME6a, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TreesApiF6a.BT_FRAME6a; lia | reflexivity]).
  pose proof HGEOM as (_ & HABLK & _).
  pose proof (fakeb_ofF S p zp ds sp L LB HGEOM HATOP HAPF HIN) as HFK.
  pose proof (@DFsA6a_34.fbdi_okL _ ROM mem S p zp ds flush ra sp RNG HA HF _ AHEAPa L st LB CI HFRAME HATOP HLIVE
                SMALLOC FREL AMEMSET AMEMCPY FBSAFE TFB9 HAFR HTOP HTTS HSTKW HRWS HFK HSHS HRCA HABLK) as HFB.
  destruct (@DFsA6a_36.deflate_fast_runF _ ROM mem S p zp ds flush ra sp RNG HA HF _ AHEAPa L st LB CI HFRAME HATOP
              HLIVE TFBITS AMEMCPY FBSAFE HFB
              (DFsA6a_24.lmdif_okF ROM mem S p zp ds flush ra sp RNG HA HF AHEAPa L st LB CI HFRAME HATOP HLIVE LMR)
              AMEMSET regs HSAFE HHEAP HTTS HRO P4 P10 P11 P2 P1)
    as (R & mem0' & m1' & M & Hms & HLV & H10 & H2 & Hfr).
  destruct (@DFsA6a_35.fin_postL _ ROM mem S p zp ds flush ra sp RNG HA HF _ AHEAPa L st LB CI HFRAME HATOP HLIVE
              SMALLOC FREL AMEMSET AMEMCPY FBSAFE TFB9 HAFR HTOP HTTS HSTKW HRWS HFK HSHS HRCA HABLK HAF0
              mem0' m1' M _ regs HLV)
    as (HZR & HAFM & Hag & Hrod & HROM & Hgr & Hlzk & HHP & HFKK).
  exists R, M.
  replace (zw AddrAU.f_deflate_fast) with ((waddr! AddrAU.f_deflate_fast) : word) by (apply bv_eq; reflexivity).
  split; [exact Hms|]. split; [exact HZR|]. split; [exact HAFM|]. split; [exact H10|]. split; [exact H2|].
  split; [exact Hfr|]. split; [exact Hag|].
  split; [exact Hrod|]. split; [exact HROM|]. split; [exact Hgr|]. split; [exact Hlzk|].
  split; [exact HHP | exact HFKK].
Qed.

End Y.
End FXG.
