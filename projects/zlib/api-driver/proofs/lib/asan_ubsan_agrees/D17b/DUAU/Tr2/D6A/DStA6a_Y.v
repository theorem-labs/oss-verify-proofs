(*            (shared C5               , rules                ):                             ,                 11-15 text                          (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* RETARGET     (                    ,                                 +                     the range WITHOUT addr!, as the placed DeflKitF6a): 1 code place(s) where an 11-15 Both image value stood in DECIMAL -> the AU value by name; the family's forms: (the 11-15 image range -> rng RNG AddrAU.img_lo (AddrAU.img_hi - AddrAU.img_lo); the 11-15 image shadow -> rng RNG (shadow_of AddrAU.img_lo) (shadow_of AddrAU.img_hi - shadow_of AddrAU.img_lo); the .got slot / shadow variable -> AddrAU.a___asan_memcpy_2 / AddrAU.d___asan_shadow_memory_dynamic_address = ShadowA.A_SHGOT / A_SHVAR; a call return -> addr! (AddrAU.f__tr_stored_block + 0x39c)); 0 comment place(s) whose 11-15 listing addresses became symbol + offset. retarget_r5 (TOOLS         ,            ): no hex literal to retarget. *)
(*           PROOF-USING PINS (           ;                   ): the 4 Section lemmas pinned with the lists Set Suggest Proof Using gave for this text as ported (round sug2 over     ; all four use no Section name). Proof text otherwise as ported; the closed statements are kernel-compared with the pristine port (cmp/Chk_defl_DStA6a_Y). *)
(* reloc14 339fa5f801dbaf311ca62c88c10d928e *)
(*                    (ASan deflate kit, footprint form): deflate_stored against the block functions' contract
   DeflBlkApiF6a.lz_contract6aF (r2; the crc tables' footprint from DKF's image shadow, DeflKitF6a r2): the caller's kit at FR = 0 widened to
   the 320-byte frame's view (dkha_widenA; zlib 1.4, 352 at 1.3.1), the whole function at that view (DStA6a_X.deflate_stored_runA), its post
   facts (DStA6a_X.DI_fin_stA), the frame's shadow given back at exit (af_unwidenA: the shadow lies in the shadow gap,
   apart from every region the run writes), and the heap kept by a frame argument over the write set ZRFo
   (FrameHeapA.aheap_frame_a, a Section hypothesis: every written range is the stack window above ATOP + 4096 or inside
   a live block by lz_live). deflate_stored makes no fake frame, so fake_out L enters the post only by weakening.
   r3: lz_contract6aF r3's two last premises (the state's window, the fake frame's place) are not needed here.
   r4: lz_contract6aF r4's W1-W5 are not needed here either; its post item (f), the live blocks kept outside ZRFo,
   follows from the run's agree_out over ZRFo alone (keep_of_agreeY). *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require CkStmtF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require FrameA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require FrameHeapA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DeflBlkApiF6a.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache.

(** * Write sets: a franges list as Frame intervals, its empty ranges dropped *)
Definition lz_ivlsA (F : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.franges) : list OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.ivl :=
  List.map (fun r => (fst r, fst r + snd r)) (List.filter (fun r => 0 <? snd r) F).

Lemma munch_of_agreeA : forall (F : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.franges) (m m' : word -> option byte),
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.agree_out F m m' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.munch (lz_ivlsA F) m m'.
Proof.
  intros F m m' H x Hx. apply H. clear H. revert Hx. unfold lz_ivlsA.
  induction F as [|[lo n] F IH]; cbn [List.filter List.map in_franges Frame.outside fst snd]; [tauto|].
  destruct (0 <? n) eqn:E; cbn [List.map Frame.outside fst snd].
  - intros [H1 H2] [Hin|Hin]; [apply H1; lia | exact (IH H2 Hin)].
  - intros H2 [Hin|Hin]; [apply Z.ltb_ge in E; lia | exact (IH H2 Hin)].
Qed.

Lemma forall_ivlsA : forall (P : Z -> Z -> Prop) (F : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.franges),
  Forall (fun r => 0 < snd r -> P (fst r) (snd r)) F -> Forall (fun iv => P (fst iv) (snd iv - fst iv)) (lz_ivlsA F).
Proof.
  intros P F. unfold lz_ivlsA. induction F as [|[lo n] F IH]; intros H; [cbn [List.filter List.map]; constructor|].
  apply Forall_cons_iff in H. destruct H as [Hr HF]. cbn [List.filter fst snd].
  destruct (0 <? n) eqn:E; cbn [List.map]; [|exact (IH HF)].
  constructor; [|exact (IH HF)]. cbn [fst snd] in *. replace (lo + n - lo) with n by lia.
  apply Hr. apply Z.ltb_lt in E. exact E.
Qed.

Lemma in_franges_appY : forall (F G : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.franges) x, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.in_franges (F ++ G) x <-> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.in_franges F x \/ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.in_franges G x.
Proof.
  induction F as [|[lo n] F IH]; intros G x; cbn [app in_franges]; [tauto|]. rewrite IH. tauto.
Qed.

(** the checksum tables' shadow windows lie in the image's shadow (DeflKitF6a.dkf_imgsh) *)
Lemma ck_tabs_of_imgshA : forall RNG, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_lo) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_lo) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.CkStmtF6a.ck_tabs_rngF RNG.
Proof.
  intros RNG H. unfold CkStmtF6a.ck_tabs_rngF, win_shad_rng.
  split; [|split; [|split]]; (eapply rng_sub; [exact H | ..]); vm_compute; intro Hc; discriminate Hc.
Qed.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

(** * The caller's kit (FR = 0) at a callee frame's view, and the frame's shadow given back *)
Lemma dkha_widenA : forall ROM mem S p zp ds flush ra sp K FR',
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflKitA6a.DKHA ROM mem S p zp ds flush ra sp K 0 -> 0 <= FR' < K -> FR' mod 16 = 0 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflKitA6a.DKHA ROM mem S p zp ds flush ra sp K FR'.
Proof using .   (*            pinned (           ), the Section names this proof uses;          's pin tool *)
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

Lemma af_unwidenA : forall S p zp ds sp K FR (m : word -> option byte),
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflKitA6a.AF6a S p zp ds sp K FR m -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m (sp - FR) FR ->
  0 < FR < K -> (sp - K) mod 8 = 0 -> (sp - FR) mod 8 = 0 -> 0 <= sp - K -> sp <= 2 ^ 47 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflKitA6a.AF6a S p zp ds sp K 0 m.
Proof using .   (*            pinned (           ), the Section names this proof uses;          's pin tool *)
  intros S p zp ds sp K FR m (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9 & A10 & A11 & A12 & A13 & A14 & A15) HZ HF H1 H2 H3 H4.
  unfold AF6a. do 8 (split; [assumption|]). split.
  - unfold StackA.stk_shz0 in *.
    replace (sp - FR - (K - FR)) with (sp - K) in A9 by lia.
    replace (sp - 0 - (K - 0)) with (sp - K) by lia. replace (K - 0) with ((K - FR) + FR) by lia.
    apply ShadowKitA.shz0_app; [lia | lia | lia | exact H1 | replace (sp - K + (K - FR)) with (sp - FR) by lia; exact H2
                                | lia | exact A9 | replace (sp - K + (K - FR)) with (sp - FR) by lia; exact HZ].
  - repeat (split; [assumption|]). assumption.
Qed.

Section Y. Context {rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.runConstT}.
Variable AHEAPa : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.alayout -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.astate -> list OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablock -> (word -> option byte) -> Prop.
Variable CI : list (Z * Z).
Hypothesis HFRAME : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FrameHeapA.aheap_frame_a AHEAPa CI.
Hypothesis TFBITS : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TrSmallApiF6a.tr_flush_bits_run6aF.
Hypothesis AMEMCPY : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.CalleeFk6a.asan_memcpy_run6aFk.
Hypothesis ADLERF : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.CkStmtF6a.adler32_run6aF.
Hypothesis CRCF : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.CkStmtF6a.crc32_run6aF.

(* a region of the write set that lz_live puts in a live block (or that is empty) *)
Local Ltac blk_rng :=
  match goal with
  | H : _ = 0 \/ (exists b, In b ?LB /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr b <= ?A /\ _) |- context [?A] =>
      let b := fresh "b" in let Hb := fresh "Hb" in let B1 := fresh "B1" in let B2 := fresh "B2" in
      destruct H as [H|(b & Hb & B1 & B2)]; [exfalso; lia | right; left; exists b; split; [exact Hb|]; split; lia]
  end.

(** every nonempty range of the write set ZRFo is a client range of the heap *)
Lemma lz_client_rngA : forall (LB : list OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablock) K S sp p zp ds olen',
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.ATOP + 4096 + K <= sp -> sp <= 2 ^ 47 ->
  0 <= olen' <= Z.of_nat (length (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.cs_out_rev (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strm ds))) + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.cs_avail_out (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strm ds) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflBlkApiF6a.lz_live LB S p zp ds ->
  Forall (fun r => 0 < snd r -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aclient_range CI LB (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.ATOP + 4096) (fst r) (snd r))
         (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S.DeflBlkApi6_free.ZRFo K S sp p zp ds olen').
Proof using .   (*            pinned (           ), the Section names this proof uses;          's pin tool *)
  intros LB K S sp p zp ds olen' HT Hs Ho HL.
  destruct HL as [HL _]. unfold DeflBlkApiF6a.lz_wregions in HL.
  repeat match type of HL with Forall _ (_ :: _) => apply Forall_cons_iff in HL; destruct HL as [? HL] end.
  cbn [fst snd] in *. unfold ZRFo, ds6_SIZE, dsl_SIZE in *.
  repeat (apply Forall_cons; [intros Hpos; cbn [fst snd] in Hpos |- *;
                               unfold AMalloc_iface.aclient_range, AMalloc_iface.aclient_app_range;
                               first [left; left; lia | blk_rng] |]).
  apply Forall_nil.
Qed.

(** r4 (f): a run that keeps every byte outside W keeps the live blocks outside W *)
Lemma keep_of_agreeY : forall W LB (m m' : word -> option byte), OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.agree_out W m m' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FrameA.fk_keep_out W LB m m'.
Proof using .   (*            pinned (           ), the Section names this proof uses;          's pin tool *)
  intros W LB m m' H a Ha HW _. apply H.
  rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. cbn [Z.of_N].
  rewrite Z.mod_small by lia. exact HW.
Qed.

(* both (                       , the split by name): the WALK part of the ASan template, DSTORED_SAFEA and
   deflate_stored_run6aF_ok (the whole of deflate_stored over DStA6a_1 / _E / _X), is Both/D6A/DStA6a_YW.v, written
   with the both re-walk of deflate_stored. This text holds the template's non-walk part only: the lemmas other
   families cite (in_franges_appY, dkha_widenA, af_unwidenA, munch_of_agreeA, lz_ivlsA, lz_client_rngA,
   forall_ivlsA) and their neighbours, unchanged but for the image's shadow length. *)

End Y.
End FXG.
