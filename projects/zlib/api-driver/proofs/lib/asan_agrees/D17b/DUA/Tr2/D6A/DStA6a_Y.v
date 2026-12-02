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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D6S Require Import DS6 CalleeKits6_free DeflSlow6_1_free DeflSlow6_2_free.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux DSLayout ZSLayout FillWinMem TreeMem BitsModel BitsModel2 RomRead TreesRod FlushBlockModel BitsLib BuildTreeLib DeflM STower.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import ZIface DeflateState Trees TreeModel SendModel DeflateLz DeflateBlk Deflate LmatchModel FillWinModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import RefDeflStored2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Mem Frame RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA StackA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require ShadowKitA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require AsanCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require ABase AFake_iface AMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Segs6a DS6a DKBase6a TreesRod6a TreesApi6a TrApi6a DeflBlkApi6a DeflKit6a ShadowE1 ShadowSym Callee6a CalleeF6a CalleeFk6a DeflKitA6a TrSmallApiF6a DeflKitF6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require CkStmtF6a FrameA FrameHeapA DeflBlkApiF6a DStA6a_1 DStA6a_E DStA6a_X.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache.

(** * Write sets: a franges list as Frame intervals, its empty ranges dropped *)
Definition lz_ivlsA (F : franges) : list Frame.ivl :=
  List.map (fun r => (fst r, fst r + snd r)) (List.filter (fun r => 0 <? snd r) F).

Lemma munch_of_agreeA : forall (F : franges) (m m' : word -> option byte),
  agree_out F m m' -> Frame.munch (lz_ivlsA F) m m'.
Proof.
  intros F m m' H x Hx. apply H. clear H. revert Hx. unfold lz_ivlsA.
  induction F as [|[lo n] F IH]; cbn [List.filter List.map in_franges Frame.outside fst snd]; [tauto|].
  destruct (0 <? n) eqn:E; cbn [List.map Frame.outside fst snd].
  - intros [H1 H2] [Hin|Hin]; [apply H1; lia | exact (IH H2 Hin)].
  - intros H2 [Hin|Hin]; [apply Z.ltb_ge in E; lia | exact (IH H2 Hin)].
Qed.

Lemma forall_ivlsA : forall (P : Z -> Z -> Prop) (F : franges),
  Forall (fun r => 0 < snd r -> P (fst r) (snd r)) F -> Forall (fun iv => P (fst iv) (snd iv - fst iv)) (lz_ivlsA F).
Proof.
  intros P F. unfold lz_ivlsA. induction F as [|[lo n] F IH]; intros H; [cbn [List.filter List.map]; constructor|].
  apply Forall_cons_iff in H. destruct H as [Hr HF]. cbn [List.filter fst snd].
  destruct (0 <? n) eqn:E; cbn [List.map]; [|exact (IH HF)].
  constructor; [|exact (IH HF)]. cbn [fst snd] in *. replace (lo + n - lo) with n by lia.
  apply Hr. apply Z.ltb_lt in E. exact E.
Qed.

Lemma in_franges_appY : forall (F G : franges) x, in_franges (F ++ G) x <-> in_franges F x \/ in_franges G x.
Proof.
  induction F as [|[lo n] F IH]; intros G x; cbn [app in_franges]; [tauto|]. rewrite IH. tauto.
Qed.

(** the checksum tables' shadow windows lie in the image's shadow (DeflKitF6a.dkf_imgsh) *)
Lemma ck_tabs_of_imgshA : forall RNG, rng RNG (shadow_of AddrA.img_lo) (shadow_of AddrA.img_hi - shadow_of AddrA.img_lo) -> CkStmtF6a.ck_tabs_rngF RNG.
Proof.
  intros RNG H. unfold CkStmtF6a.ck_tabs_rngF, win_shad_rng.
  split; [|split; [|split]]; (eapply rng_sub; [exact H | ..]); vm_compute; intro Hc; discriminate Hc.
Qed.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

(** * The caller's kit (FR = 0) at a callee frame's view, and the frame's shadow given back *)
Lemma dkha_widenA : forall ROM mem S p zp ds flush ra sp K FR',
  DKHA ROM mem S p zp ds flush ra sp K 0 -> 0 <= FR' < K -> FR' mod 16 = 0 ->
  DKHA ROM mem S p zp ds flush ra sp K FR'.
Proof.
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
  AF6a S p zp ds sp K FR m -> shz0 s6a_segs m (sp - FR) FR ->
  0 < FR < K -> (sp - K) mod 8 = 0 -> (sp - FR) mod 8 = 0 -> 0 <= sp - K -> sp <= 2 ^ 47 ->
  AF6a S p zp ds sp K 0 m.
Proof.
  intros S p zp ds sp K FR m (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9 & A10 & A11 & A12 & A13 & A14 & A15) HZ HF H1 H2 H3 H4.
  unfold AF6a. do 8 (split; [assumption|]). split.
  - unfold StackA.stk_shz0 in *.
    replace (sp - FR - (K - FR)) with (sp - K) in A9 by lia.
    replace (sp - 0 - (K - 0)) with (sp - K) by lia. replace (K - 0) with ((K - FR) + FR) by lia.
    apply ShadowKitA.shz0_app; [lia | lia | lia | exact H1 | replace (sp - K + (K - FR)) with (sp - FR) by lia; exact H2
                                | lia | exact A9 | replace (sp - K + (K - FR)) with (sp - FR) by lia; exact HZ].
  - repeat (split; [assumption|]). assumption.
Qed.

Section Y. Context {rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.RunConst.runConstT}.
Variable AHEAPa : ABase.alayout -> footprint -> AsanCtrl.astate -> list ABase.ablock -> (word -> option byte) -> Prop.
Variable CI : list (Z * Z).
Hypothesis HFRAME : FrameHeapA.aheap_frame_a AHEAPa CI.
Hypothesis TFBITS : tr_flush_bits_run6aF.
Hypothesis AMEMCPY : asan_memcpy_run6aFk.
Hypothesis ADLERF : CkStmtF6a.adler32_run6aF.
Hypothesis CRCF : CkStmtF6a.crc32_run6aF.

(* a region of the write set that lz_live puts in a live block (or that is empty) *)
Local Ltac blk_rng :=
  match goal with
  | H : _ = 0 \/ (exists b, In b ?LB /\ ABase.ab_addr b <= ?A /\ _) |- context [?A] =>
      let b := fresh "b" in let Hb := fresh "Hb" in let B1 := fresh "B1" in let B2 := fresh "B2" in
      destruct H as [H|(b & Hb & B1 & B2)]; [exfalso; lia | right; left; exists b; split; [exact Hb|]; split; lia]
  end.

(** every nonempty range of the write set ZRFo is a client range of the heap *)
Lemma lz_client_rngA : forall (LB : list ABase.ablock) K S sp p zp ds olen',
  RunConst.ATOP + 4096 + K <= sp -> sp <= 2 ^ 47 ->
  0 <= olen' <= Z.of_nat (length (cs_out_rev (ds_strm ds))) + cs_avail_out (ds_strm ds) ->
  DeflBlkApiF6a.lz_live LB S p zp ds ->
  Forall (fun r => 0 < snd r -> AMalloc_iface.aclient_range CI LB (RunConst.ATOP + 4096) (fst r) (snd r))
         (ZRFo K S sp p zp ds olen').
Proof.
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
Lemma keep_of_agreeY : forall W LB (m m' : word -> option byte), agree_out W m m' -> FrameA.fk_keep_out W LB m m'.
Proof.
  intros W LB m m' H a Ha HW _. apply H.
  rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. cbn [Z.of_N].
  rewrite Z.mod_small by lia. exact HW.
Qed.

(** * deflate_stored's model obligations: the pending buffer's size and the walk's model facts (U's SPRE) *)
Definition DSTORED_SAFEA (ds : deflate_state) (flush : Z) : Prop :=
  5 <= ds_pending_buf_size ds < 2 ^ 31 /\ DStA6a_X.SPREA ds flush.

Theorem deflate_stored_run6aF_ok : forall ROM,
  DeflBlkApiF6a.lz_contract6aF AHEAPa ROM AddrA.f_deflate_stored DStA6a_1.DSTORED_FRAME6a deflate_stored DSTORED_SAFEA.
Proof.
  intros ROM RNG L st LB mem S p zp ds flush ra sp regs _ _ HA0 HF (HPBS & HSP) _ _ _ HHEAP _ _ HATOP _ _ HLIVE
         _ _ _ _ _ P10 P11 P2 P1.
  pose proof (ck_tabs_of_imgshA RNG (dkf_imgsh _ _ _ _ _ _ _ HF)) as HTABF.
  pose proof (dka_af _ _ _ _ _ _ _ _ _ _ _ HA0) as HAF0.
  pose proof (dka_al _ _ _ _ _ _ _ _ _ _ _ HA0) as (Hs16 & _ & _).
  pose proof (dka_hi _ _ _ _ _ _ _ _ _ _ _ HA0) as HHI.
  assert (HA : DKHA ROM mem S p zp ds flush ra sp DStA6a_1.DSTORED_FRAME6a DStA6a_1.DSTORED_FR6a)
    by (apply dkha_widenA; [exact HA0 | unfold DStA6a_1.DSTORED_FR6a, DStA6a_1.DSTORED_FRAME6a; lia | reflexivity]).
  destruct (DStA6a_X.deflate_stored_runA ROM mem S p zp ds flush ra sp RNG HA HF HPBS TFBITS AMEMCPY ADLERF CRCF HTABF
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
  { apply (af_unwidenA S p zp ds sp DStA6a_1.DSTORED_FRAME6a DStA6a_1.DSTORED_FR6a M HAF HZM);
      unfold DStA6a_1.DSTORED_FR6a, DStA6a_1.DSTORED_FRAME6a, HIGHMEM_LO in *;
      [lia | Z.div_mod_to_equations; lia | Z.div_mod_to_equations; lia | lia | lia]. }
  (* the heap: the run writes only ZRFo *)
  assert (HHEAP' : AHEAPa L RNG st LB M).
  { apply (HFRAME L RNG st LB mem M
             (lz_ivlsA (ZRFo DStA6a_1.DSTORED_FRAME6a S sp p zp ds (Z.of_nat (length (cs_out_rev (ds_strm XF)))))) HHEAP).
    - exact (munch_of_agreeA _ _ _ HagO).
    - exact (ShadowKitA.wmono_grow s6a_segs mem M Hgr).
    - apply (forall_ivlsA (AMalloc_iface.aclient_range CI LB (RunConst.ATOP + 4096))).
      apply lz_client_rngA; [exact HATOP | lia | lia | exact HLIVE]. }
  exists R, M.
  replace (zw AddrA.f_deflate_stored) with ((waddr! AddrA.f_deflate_stored) : word) by (apply bv_eq; reflexivity).
  split; [exact Hms|]. split; [exact HZR|]. split; [exact HAFM|]. split; [exact H10|]. split; [exact H2|].
  split; [exact Hfr|].
  split; [eapply agree_out_weaken; [exact HagO | intros x Hx; apply in_franges_appY; left; exact Hx]|].
  split; [exact Hrod|]. split; [exact HROM|]. split; [exact Hgr|]. split; [exact Hlzk|]. split; [exact HHEAP'|].
  exact (keep_of_agreeY _ LB mem M HagO).
Qed.

End Y.
End FXG.
