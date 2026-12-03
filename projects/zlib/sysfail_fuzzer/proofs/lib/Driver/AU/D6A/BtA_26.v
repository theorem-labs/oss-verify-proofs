(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Sem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import
  SymEx2Expr SymEx2 SymEx2Tac MemRel DSLayout BitsLib BuildTreeLib TreesRod MemFill.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface DeflateState Trees TreeModel SendModel GenBitlenModel
  CompressModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem Frame Step CellBridge Cells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AFake_iface. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import StackA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import LayoutA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import RTlsA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowWrA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ShadowKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import DKBase6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import TreesApi6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import TrApi6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import RtCellsA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import Callee6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import CalleeF6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import CalleeFk6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import DeflKitA6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import TreesRod6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import TrInitApi6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import FrameA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import BtFrameFk6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import TreesRodA6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import TreesApiF6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import ShadowE1. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import ShadowSym.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require FrameHeapA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require BtA_25.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require BtKeepA.
Import ListNotations.
Local Open Scope Z_scope.
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.FPState}.
Context {rc : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.RunConst.runConstT}.

Local Abbreviation FKBa c F := (ABase.mkABlock (ABase.ABFake c) F (AFake_iface.fk_fsize c)).

 
Lemma cell1_byte : forall m a, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs m a 1 0 -> AddrAUS.img_hi <= a < 2 ^ 64 -> m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw a) = Some (Z_to_bv 8 0).
Proof using.
  intros m a H Ha. unfold cell in H. rewrite Mem.rdn_unfold in H.
  destruct (Mem.mrd s6a_segs m (zw a)) as [b|] eqn:E; [|discriminate].
  cbn in H. injection H as Hb. subst b.
  change s6a_segs with DAUSImg.psegsAUS in E. rewrite DAUSImg.ref_mrd_overlay in E; [exact E|].
  right. rewrite u_zw_small by lia. lia.
Qed.

Lemma wr_at_mapped : forall m a n, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.wr_at OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs m a n -> AddrAUS.img_hi <= a -> a + n <= 2 ^ 64 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.mapped m a n.
Proof using.
  intros m a n (H0 & H1 & H) Ha Hn x Hx. specialize (H (bv_unsigned x - a) ltac:(lia)).
  replace (Mem.wa (a + (bv_unsigned x - a))) with x in H.
  - change s6a_segs with DAUSImg.psegsAUS in H. rewrite DAUSImg.ref_wview_overlay in H; [exact H|].
    right. lia.
  - apply bv_eq. pose proof (bv_unsigned_in_range 64 x) as Rx. change (bv_modulus 64) with (2 ^ 64) in Rx.
    rewrite Mem.wa_unsigned by lia. lia.
Qed.

Lemma rom_clear_far : forall (G : franges) m m' lo hi, RomRead.rom_clear m lo hi -> agree_out G m m' ->
  (forall x, in_franges G x -> ~ (lo <= x < hi)) -> RomRead.rom_clear m' lo hi.
Proof using. intros G m m' lo hi H HA HG x Hx. rewrite (HA x); [exact (H x Hx)|]. intro Hin. exact (HG _ Hin Hx). Qed.

Lemma trees_rod_far : forall (G : franges) m m', trees_rod_clearA m -> agree_out G m m' ->
  (forall x, in_franges G x -> ~ (IMG6A_LO <= x < IMG6A_HI)) -> trees_rod_clearA m'.
Proof using.
  intros G m m' (H1 & H2) HA HG. split; (eapply rom_clear_far; [eassumption | exact HA |]);
    intros x Hx Hr; apply (HG x Hx); unfold IMG6A_LO, IMG6A_HI, SDL_A in *; cbn [tr_lo tr_hi R6a] in Hr; lia.
Qed.

Lemma agree_app_l : forall (G E : franges) m m', agree_out G m m' -> agree_out (G ++ E) m m'.
Proof using. intros G E m m' H. eapply agree_out_weaken; [exact H | intros x Hx; apply BtA_25.in_franges_app_l; exact Hx]. Qed.
Lemma agree_app_r : forall (G E : franges) m m', agree_out E m m' -> agree_out (G ++ E) m m'.
Proof using.
  intros G E m m' H. eapply agree_out_weaken; [exact H|].
  intros x Hx. apply BtA_25.in_franges_app. right. exact Hx.
Qed.

 
Lemma BR_winX : forall (F : franges) mem0 S p PBL m m' s (G : franges), BRH F S p PBL ->
  BR6a F mem0 S p PBL m s -> agree_out G m m' -> (forall x, in_franges G x -> in_franges F x) ->
  disj_franges G S dsl_SIZE -> disj_franges G (p_pending_buf p) PBL -> (forall x, m x <> None -> m' x <> None) ->
  BR6a F mem0 S p PBL m' s.
Proof using.
  intros F mem0 S p PBL m m' s G HLb (A & B & C & D & E & H & I & J & K) Hag HGF HdS HdP Hgr.
  pose proof HLb as (HS & HPB & _). unfold dsl_SIZE in *.
  assert (Dsub : forall a n, S <= a -> a + n <= S + 5968 -> disj_franges G a n).
  { intros a n H1 H2 x Hx. apply HdS. lia. }
  unfold BR. split; [eapply dsl_scalars_agree; [exact A | exact Hag | exact HdS | lia | unfold dsl_SIZE; lia]|].
  split.
  { destruct B as (B1 & B2 & B3 & B4 & B5 & B6 & B7 & B8 & B9). unfold dsl_arrays.
    repeat split; (eapply cells_agree_out; [exact Hag | apply Dsub; lia | cbn; lia | lia | lia | eassumption]). }
  split; [exact C|].
  split; [eapply cells_agree_out; [exact Hag | replace (1 * PBL) with PBL by lia; exact HdP | cbn; lia | lia | lia | exact D]|].
  split; [exact E|].
  split; [eapply agree_out_trans; [exact H | eapply agree_out_weaken; [exact Hag | exact HGF]]|].
  split; [intros x Hx; apply Hgr; apply I; exact Hx|]. split; [intros x Hx; apply Hgr; apply J; exact Hx|].
  intros x Hx. apply Hgr. apply K. exact Hx.
Qed.

Section Asm.
Variable AHEAPa : ABase.alayout -> footprint -> AsanCtrl.astate -> list ABase.ablock -> (word -> option byte) -> Prop.
Variable CI : list (Z * Z).
Hypothesis HFH : FrameHeapA.aheap_frame_a AHEAPa CI.

 
Lemma heap_keep : forall L RNG st LB (m m' : word -> option byte) (G : franges),
  AHEAPa L RNG st LB m -> agree_out G m m' -> mem_grows m m' ->
  (forall r, In r G -> AMalloc_iface.aclient_range CI LB (ATOP + 4096) (fst r) (snd r)) ->
  AHEAPa L RNG st LB m'.
Proof using HFH.
  intros L RNG st LB m m' G H HA Hg HG.
  apply (HFH L RNG st LB m m' (map (fun r => (fst r, fst r + snd r)) G) H).
  - intros x Hx. apply HA. clear - Hx. induction G as [|[a n] G IH]; [intros []|].
    cbn [map fst snd Frame.outside] in Hx. destruct Hx as [H1 H2]. intros [H|H]; [lia | exact (IH H2 H)].
  - apply ShadowKitA.wmono_grow. exact Hg.
  - apply Forall_forall. intros iv Hiv. apply in_map_iff in Hiv. destruct Hiv as ([a n] & <- & Hin).
    cbn [fst snd]. replace (a + n - a) with n by lia. exact (HG (a, n) Hin).
Qed.



Lemma acr_stack : forall LB' a n, ATOP + 4096 <= a -> a + n <= 2 ^ 47 ->
  AMalloc_iface.aclient_range CI LB' (ATOP + 4096) a n.
Proof using. intros LB' a n H1 H2. left. left. lia. Qed.
Lemma acr_stack_sh : forall LB' A n, ATOP <= 8 * (A - AsanEmbed.ASHOFF) -> 8 * (A - AsanEmbed.ASHOFF) + 8 * n <= 2 ^ 47 ->
  AMalloc_iface.aclient_range CI LB' (ATOP + 4096) A n.
Proof using. intros LB' A n H1 H2. right. right. left. lia. Qed.
Lemma acr_block : forall LB' b a n, In b LB' -> ABase.ab_addr b <= a -> a + n <= ABase.ab_addr b + ABase.ab_size b ->
  AMalloc_iface.aclient_range CI LB' (ATOP + 4096) a n.
Proof using. intros LB' b a n Hb H1 H2. right. left. exists b. auto. Qed.
Lemma acr_fake_sh : forall LB' c FA A n, In (FKBa c FA) LB' -> FA <= 8 * (A - AsanEmbed.ASHOFF) ->
  8 * (A - AsanEmbed.ASHOFF) + 8 * n <= FA + AFake_iface.fk_fsize c ->
  AMalloc_iface.aclient_range CI LB' (ATOP + 4096) A n.
Proof using. intros LB' c FA A n Hb H1 H2. right. right. right. right. exists c, FA, (AFake_iface.fk_fsize c). auto. Qed.
End Asm.
End FXG.
