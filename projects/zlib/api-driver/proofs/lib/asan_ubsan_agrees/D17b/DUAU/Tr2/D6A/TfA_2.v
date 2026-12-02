(*                      PORT-AHEAD DRAFT for               (                  ; its                    ;           
   row D6A/TfA_* stays              's): D17b/DUAU/Tr2/D6A/TfA_2.v. (Draft as written then; built and published by         , see l.9.)
                                       md5                                  (five-test guard   ; md5 = the handover's).
   TOOLS: bundle                           (TOOLS b06fdb61): port_r4 +            ; retarget_r5 <      Both AddrA>
   <     AddrAU>             (no row); decscan r17; relabel_au r17        
        no 11-15 image value in this text (decscan r17: value bounds only).
   VALUES kept: 1 x 2^16 bound.
   REVIEW (REVIEW-DEC=1): REVIEW-DEC: value bounds.
   COMMENT ADDRESSES (11-15 / dis-listing numbers in comments; clean before publishing): none. WRITER          (           row D6A/TfA_* moved          ): built over                    plus     copies of published inputs; Proof using pins (           ) from Set Suggest Proof Using.     decscan r17: 1 hit, l.295 the 2^16 bound on tree_dl entries (a 16-bit value bound, not an address): kept. *)
(*            (shared C5               , rules                ):                          ,                 11-15 text                       (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*                             (      ): over                                                         1 border Require(s) re-pointed at the twin's D17b/ texts, 9 line(s) changed; nothing else differs *)
(* seat P               the both MIDDLE twin of             (template md5                                 ); Require statements twinned at template l.8,21,23,24,25,28; image name x0; '(sp - 112)' -> '(sp - 128)' x2 at l.2,77 ; '4608' -> 'OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Both.D6A.TreesApiF6a.BT_FRAME6a' x13 at l.112,118,121,131,137,148,199,231,252,296,344,367,416 *)
(* seat P, by hand after the tool: the callee-window bound 4608 is written from the laid name BT_FRAME6a (          's
   callee-window class); five proof lines take BT_FRAME6a into their unfold lists for it (fmin_gc; the four asserts
   HK before the init_block, send_tree, compress_block and _tr_stored_block calls). *)
(*         (ASan trees.c,          ): _tr_flush_block on the dsl ASan image, part 2: the five callees from the walk's
   frame (sp - 128), each from its TreesApiF6a / TrInitApi6a / TrStoredApi6a contract (a Section hypothesis): FI and the
   heap predicate across the call, the frame's own cells kept. A callee gets the state, the pending buffer and its own
   window below the frame (D6U/TrStored6u's Fmin), build_tree also the fake region with its shadow. F4 (r10): build_tree
   keeps the live blocks outside the state (build_tree_run6aF r8), which keeps FI's live-block keep and
   strm->data_type's cell even inside a live fake frame. NEW. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import
  SymEx2Expr SymEx2 SymEx2Tac MemRel DSLayout BitsLib BuildTreeLib TreesRod.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface DeflateState Trees TreeModel SendModel GenBitlenModel
  CompressModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require RefSendTree4.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Mem Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AFake_iface. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import RTlsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowWrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require ShadowKitA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DKBase6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TreesApi6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TrApi6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import RtCellsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Callee6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import CalleeF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import CalleeFk6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DeflKitA6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TreesRod6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TrInitApi6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import FrameA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import BtFrameFk6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TreesRodA6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TreesApiF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TrStoredApi6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowE1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowSym. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TfA_1.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require FrameHeapA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require BtA_23. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require BtA_25. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require BtA_26. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require BtKeepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require TrStored6u.
Import ListNotations.
Local Open Scope Z_scope.
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.
Context {rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.runConstT}.

Local Abbreviation Fmin := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.TrStored6u.Fmin.

(* D6U/TrStored6u's BR_self / BR_back over BR6a *)
Lemma BR_selfA : forall F Fc mem0 S p PBL m s, BR6a F mem0 S p PBL m s -> BR6a Fc m S p PBL m s.
Proof using .
  intros F Fc mem0 S p PBL m s (A & B & C & D & E & G & H & I & J). unfold BR.
  repeat (split; [assumption|]). split; [apply agree_out_refl|]. split; [exact H|]. split; [exact I|]. intros x Hx; exact Hx.
Qed.

Lemma BR_backA : forall F Fc mem0 S p PBL m m' s0 s,
  BR6a F mem0 S p PBL m s0 -> BR6a Fc m S p PBL m' s -> (forall x, in_franges Fc x -> in_franges F x) ->
  BR6a F mem0 S p PBL m' s /\ agree_out Fc m m'.
Proof using .
  intros F Fc mem0 S p PBL m m' s0 s HB HB' HFc.
  pose proof (BR_out _ _ _ _ _ _ _ _ _ _ _ HB') as (_ & _ & _ & _ & Hag & _).
  split; [| exact Hag].
  eapply BR_rebase; [exact HB|]. eapply BR_weaken; [exact HB' | exact HFc].
Qed.

Lemma BRH_app : forall G H S p PBL, BRH G S p PBL -> BRH (G ++ H) S p PBL.
Proof using .
  intros G H S p PBL (A1 & A2 & A3 & A4 & A5 & A6 & A7).
  assert (K : forall a n, sub_franges G a n -> sub_franges (G ++ H) a n).
  { intros a n Hs x Hx. apply BtA_25.in_franges_app. left. exact (Hs x Hx). }
  unfold BRH. repeat (split; [assumption|]). split; [apply K; exact A4|]. split; [apply K; exact A5|].
  split; [apply K; exact A6 | apply K; exact A7].
Qed.

Section Asm.
Variable AHEAPa : ABase.alayout -> footprint -> AsanCtrl.astate -> list ABase.ablock -> (word -> option byte) -> Prop.
Variable CI : list (Z * Z).
Hypothesis HFH : FrameHeapA.aheap_frame_a AHEAPa CI.

Section Walk.
Variables (F : franges) (mem0 mem : word -> option byte).
Variables (S : Z) (p : ds_ptrs) (PBL : Z) (ds : deflate_state) (ra : word) (sp : Z).
Variables (buf : option Z) (bufp len last : Z).
Variables (RNG : footprint) (L : ABase.alayout) (LB : list ABase.ablock) (st : AsanCtrl.astate).
Local Abbreviation PB := (p_pending_buf p).
Local Abbreviation SP := (sp - 128).
Local Abbreviation BRm := (BR6a F mem0 S p PBL).
Local Abbreviation FA := (ABase.al_fake L).

Hypothesis HH : TFHa F mem0 mem S p PBL ds ra sp buf bufp len last RNG L LB.
Local Abbreviation FI := (TfA_1.FI F mem0 mem S p PBL sp L LB).
Local Abbreviation GC := (TfA_1.GC S p PBL sp).
Local Abbreviation GFB := (TfA_1.GFB S p PBL sp L).
Local Abbreviation GALL := (TfA_1.GALL S p PBL sp L).
Local Abbreviation fi_step := (TfA_1.fi_step F mem0 mem S p PBL sp L LB).

Let HLb : BRH F S p PBL := tfa_L HH.
Let Hcf : call_frame F mem S PB PBL sp TFB_FRAME6a := tfa_fr HH.
Let HUB : UBT S p := tfa_ub HH.

Hypothesis HSM : stack_malloc_run6aPFk AHEAPa 1.
Hypothesis HFR : fake_release_a AHEAPa.
Hypothesis HAM : asan_memset_run6aFk.
Hypothesis HAC : asan_memcpy_run6aFk.
Hypothesis HBT : build_tree_run6aF AHEAPa GenBitlenModel.bt_safe.
Hypothesis HCB : compress_block_run6aF.
Hypothesis HST : send_tree_run6aF.
Hypothesis HIB : init_block_run6aF.
Hypothesis HTSB : tr_stored_block_run6aF.

Lemma tf_facts : HIGHMEM_LO <= sp - TFB_FRAME6a /\ sp <= 2 ^ 47 /\ ATOP + 4096 + TFB_FRAME6a <= sp
  /\ (0 <= S /\ S + dsl_SIZE <= 2 ^ 63) /\ (0 <= PB /\ PB + PBL <= 2 ^ 63)
  /\ (S + dsl_SIZE <= sp - TFB_FRAME6a \/ sp <= S) /\ (PB + PBL <= sp - TFB_FRAME6a \/ sp <= PB) /\ 0 < PBL.
Proof using HH.
  pose proof (tf_sp_hi _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HH) as (A & B).
  pose proof (tf_ranges _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HH) as (C & D & _ & _ & _ & _ & _ & E & G & _ & _ & _ & _ & I).
  pose proof (tfa_sp1 HH) as J. repeat (split; [assumption|]). exact I.
Qed.

(* a callee's ranges: the state, the pending buffer, a window [SP - K, SP) inside the frame window *)
Lemma fmin_gc : forall K, 0 <= K <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TreesApiF6a.BT_FRAME6a -> forall x, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.in_franges (Fmin S PB PBL SP K) x -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.in_franges GC x.
Proof using .
  intros K HK x Hx. unfold Fmin, TfA_1.GC in *. cbn [in_franges] in Hx |- *.
  unfold TFB_FRAME6a, BT_FRAME6a in *. lia.
Qed.

Lemma fmin_gfb : forall K, 0 <= K <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TreesApiF6a.BT_FRAME6a -> forall x, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.in_franges (Fmin S PB PBL SP K) x -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.in_franges GFB x.
Proof using . intros K HK x Hx. apply TfA_1.gc_gfb. exact (fmin_gc K HK x Hx). Qed.

Lemma fmin_client : forall K, 0 <= K <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TreesApiF6a.BT_FRAME6a ->
  forall r, In r (Fmin S PB PBL SP K) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aclient_range CI LB (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.ATOP + 4096) (fst r) (snd r).
Proof using HH.
  intros K HK r Hr. pose proof tf_facts as (SH1 & SH2 & SP1 & _).
  unfold Fmin in Hr. destruct Hr as [<-|[<-|[<-|[]]]].
  - exact (TfA_1.gc_client _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HH CI (S, dsl_SIZE) ltac:(left; reflexivity)).
  - exact (TfA_1.gc_client _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HH CI (PB, PBL) ltac:(right; left; reflexivity)).
  - cbn [fst snd]. apply BtA_26.acr_stack; unfold TFB_FRAME6a, BT_FRAME6a in *; lia.
Qed.

Lemma fmin_off : forall K, 0 <= K <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TreesApiF6a.BT_FRAME6a -> forall x, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.in_franges (Fmin S PB PBL SP K) x -> ~ (SP <= x < sp).
Proof using HH.
  intros K HK x Hx Hin. pose proof tf_facts as (_ & _ & _ & _ & _ & HfS & HfP & _).
  unfold Fmin in Hx. cbn [in_franges] in Hx. unfold TFB_FRAME6a, BT_FRAME6a, dsl_SIZE in *. lia.
Qed.

Lemma fmin_mapped : forall K m1 m X, 0 <= K <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TreesApiF6a.BT_FRAME6a -> FI m1 m X ->
  forall x : word, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.in_franges (Fmin S PB PBL SP K) (bv_unsigned x) -> m x <> None.
Proof using .
  intros K m1 m X HK (HB & _ & _ & MF & _) x Hx.
  pose proof (BR_out _ _ _ _ _ _ _ _ _ _ _ HB) as (_ & _ & _ & _ & _ & MS & MP & _).
  unfold Fmin in Hx. cbn [in_franges] in Hx. destruct Hx as [Hx|[Hx|[Hx|[]]]].
  - apply MS. exact Hx.
  - apply MP. exact Hx.
  - apply MF. unfold TFB_FRAME6a, BT_FRAME6a in *. lia.
Qed.

Lemma fmin_noimg : forall K, 0 <= K <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TreesApiF6a.BT_FRAME6a -> forall x, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.in_franges (Fmin S PB PBL SP K) x -> ~ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DKBase6a.IMG6A_LO <= x < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DKBase6a.IMG6A_HI).
Proof using HH. intros K HK x Hx. exact (TfA_1.gfb_noimg _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HH x (fmin_gfb K HK x Hx)). Qed.

(* across a callee confined to Fc inside GFB and apart from [SP, sp), which keeps the live blocks outside GC
   (build_tree: F4, its post's fk_keep_out) *)
Lemma callee_afterK : forall (Fc : franges) m1 m m' X X',
  FI m1 m X -> (forall x, in_franges Fc x -> in_franges GFB x) -> (forall x, in_franges Fc x -> ~ (SP <= x < sp)) ->
  BR6a Fc m S p PBL m' X' -> trees_rod_clearA m' -> mem_grows m m' -> FrameA.fk_keep_out GC LB m m' ->
  FI m1 m' X' /\ agree_out Fc m m'
  /\ (forall a w v, cell s6a_segs m a w v -> SP <= a -> a + Z.of_nat w <= sp -> cell s6a_segs m' a w v).
Proof using HH.
  intros Fc m1 m m' X X' HF HG HO HB' HRC' HG' HK. pose proof HF as (HB & _).
  destruct (BR_backA F Fc mem0 S p PBL m m' X X' HB HB'
              (fun x Hx => TfA_1.gfb_F _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HH x (HG x Hx))) as [HB2 Hag].
  split; [exact (TfA_1.fi_stepK F mem0 mem S p PBL sp L LB m1 m m' X X' HF HB2 HRC'
                   (agree_out_weaken _ _ _ _ Hag HG) HG' HK)|].
  split; [exact Hag|].
  pose proof tf_facts as (SH1 & SH2 & _). unfold TFB_FRAME6a, BT_FRAME6a, HIGHMEM_LO in SH1.
  intros a w v Hc Ha1 Ha2. apply (cell_agree_out s6a_segs _ m m' a w v Hag); [| lia | lia | exact Hc].
  intros x Hx Hin. exact (HO x Hin ltac:(lia)).
Qed.

(* across a callee confined to Fc inside GC and apart from [SP, sp) *)
Lemma callee_after : forall (Fc : franges) m1 m m' X X',
  FI m1 m X -> (forall x, in_franges Fc x -> in_franges GC x) -> (forall x, in_franges Fc x -> ~ (SP <= x < sp)) ->
  BR6a Fc m S p PBL m' X' -> trees_rod_clearA m' -> mem_grows m m' ->
  FI m1 m' X' /\ agree_out Fc m m'
  /\ (forall a w v, cell s6a_segs m a w v -> SP <= a -> a + Z.of_nat w <= sp -> cell s6a_segs m' a w v).
Proof using HH.
  intros Fc m1 m m' X X' HF HG HO HB' HRC' HG'. pose proof HF as (HB & _).
  destruct (BR_backA F Fc mem0 S p PBL m m' X X' HB HB'
              (fun x Hx => TfA_1.gfb_F _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HH x (TfA_1.gc_gfb _ _ _ _ _ x (HG x Hx))))
    as [HB2 Hag].
  split; [exact (fi_step m1 m m' X X' HF HB2 HRC' (agree_out_weaken _ _ _ _ Hag HG) HG')|].
  split; [exact Hag|].
  pose proof tf_facts as (SH1 & SH2 & _). unfold TFB_FRAME6a, BT_FRAME6a, HIGHMEM_LO in SH1.
  intros a w v Hc Ha1 Ha2. apply (cell_agree_out s6a_segs _ m m' a w v Hag); [| lia | lia | exact Hc].
  intros x Hx Hin. exact (HO x Hin ltac:(lia)).
Qed.

Local Abbreviation fi_shzS := (TfA_1.fi_shzS _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HH).
Local Abbreviation fi_shzP := (TfA_1.fi_shzP _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HH).
Local Abbreviation fi_stk := (TfA_1.fi_stk _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HH).
Local Abbreviation fi_rt := (TfA_1.fi_rt _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HH).
Local Abbreviation fi_mi := (TfA_1.fi_mi _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HH).
Local Abbreviation fi_sb := (TfA_1.fi_sb _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HH).
Local Abbreviation fi_rwS := (TfA_1.fi_rwS _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HH).
Local Abbreviation fi_rwP := (TfA_1.fi_rwP _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HH).
Local Abbreviation fi_stw := (TfA_1.fi_stw _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HH).
Local Abbreviation fi_tab := (TfA_1.fi_tab _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HH).

Lemma fmin_cf : forall K m1 m X, 0 <= K <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TreesApiF6a.BT_FRAME6a -> FI m1 m X -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TreesApi6a.call_frame (Fmin S PB PBL SP K) m S PB PBL SP K.
Proof using HH.
  intros K m1 m X HK (_ & _ & _ & MF & _). pose proof tf_facts as (SH1 & SH2 & _ & _ & _ & HfS & HfP & _).
  unfold TFB_FRAME6a, BT_FRAME6a, HIGHMEM_LO in *. unfold call_frame, Fmin.
  split; [lia|]. split; [apply sub_franges_later; apply sub_franges_later; apply sub_franges_here; lia|].
  split; [intros x Hx; apply MF; lia|]. split; lia.
Qed.

Lemma noimg_S : forall x, S <= x < S + dsl_SIZE -> ~ (IMG6A_LO <= x < IMG6A_HI).
Proof using HH. intros x Hx. exact (tfa_img HH (tfa_FS HH Hx)). Qed.

Lemma stk_sub : forall m1 m X a k, FI m1 m X -> sp - TFB_FRAME6a <= a - k -> a <= sp -> 0 < k ->
  shz0 s6a_segs m (a - k) k.
Proof using HH.
  intros m1 m X a k HF H1 H2 Hk. pose proof tf_facts as (SH1 & _).
  pose proof (fi_stk m1 m X HF) as HS. unfold stk_shz0 in HS.
  apply (shz0_sub m _ _ _ _ HS); unfold HIGHMEM_LO in SH1; lia.
Qed.

Lemma rng_frame : forall a k, sp - TFB_FRAME6a <= a -> a + k <= sp -> rng RNG a k.
Proof using HH. intros a k H1 H2. eapply rng_sub; [exact (tfa_rF HH) | lia | lia]. Qed.

(* strm->data_type's cell survives a callee whose ranges miss it *)
Lemma tm_keepA : forall (Fc : franges) m m' v, agree_out Fc m m' ->
  (forall x, p_strm p + 88 <= x < p_strm p + 92 -> ~ in_franges Fc x) ->
  cell s6a_segs m (p_strm p + 88) 4 v -> cell s6a_segs m' (p_strm p + 88) 4 v.
Proof using HH.
  intros Fc m m' v Hag Hout Hc. pose proof (tfa_strm HH) as (_ & T1 & T2 & _).
  apply (cell_agree_out s6a_segs Fc m m' _ 4 v Hag); [| lia | cbn; lia | exact Hc].
  intros x Hx Hin. cbn in Hx. exact (Hout x ltac:(lia) Hin).
Qed.

Lemma tm_out_fmin : forall K, 0 <= K <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TreesApiF6a.BT_FRAME6a ->
  forall x, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.p_strm p + 88 <= x < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.p_strm p + 92 -> ~ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.in_franges (Fmin S PB PBL SP K) x.
Proof using HH.
  intros K HK x Hx Hin.
  pose proof (TfA_1.tf_ranges _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HH) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & T1 & T2 & T3 & _).
  unfold Fmin in Hin. cbn [in_franges] in Hin. unfold TFB_FRAME6a, BT_FRAME6a, dsl_SIZE in *. lia.
Qed.

(* ---------------- init_block ---------------- *)
Lemma call_ibA : forall regs m1 m X (ra' : word),
  FI m1 m X -> AHEAPa L RNG st LB m -> ret_ok ra' ->
  getr regs 10 = zw S -> getr regs 1 = ra' -> getr regs 2 = zw SP ->
  exists R m',
    mstepsF s6a_segs RNG (mkst regs (zw A6A_INIT_BLOCK) m s6a_rom) (mkst R ra' m' s6a_rom)
    /\ FI m1 m' (init_block X) /\ AHEAPa L RNG st LB m'
    /\ (forall v, cell s6a_segs m (p_strm p + 88) 4 v -> cell s6a_segs m' (p_strm p + 88) 4 v)
    /\ (forall a w v, cell s6a_segs m a w v -> SP <= a -> a + Z.of_nat w <= sp -> cell s6a_segs m' a w v)
    /\ (forall r : reg, reg_in r IB_CLOB6a = false -> getr R r = getr regs r).
Proof using HAM HFH HIB HLb HUB.
  intros regs m1 m X ra' HF HAH Hret' P10 P1 P2.
  pose proof tf_facts as (SH1 & SH2 & SP1 & _). pose proof HF as (HB & HRC & _).
  assert (HK : 0 <= IB_FRAME6a <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TreesApiF6a.BT_FRAME6a) by (unfold IB_FRAME6a, Callee6a.AM_STK, BT_FRAME6a; lia).
  destruct (HIB RNG (Fmin S PB PBL SP IB_FRAME6a) m m S p PBL X ra' regs SP HAM
              (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.TrStored6u.BRH_min F S p PBL SP IB_FRAME6a HLb) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.TrStored6u.Fmin_S _ _ _ _ _) Hret'
              (BR_selfA _ _ _ _ _ _ _ _ HB) HUB (fi_sb m1 m X HF) (fi_shzS m1 m X HF) (tfa_amS HH) (fi_rwS m1 m X HF)
              noimg_S (fmin_cf IB_FRAME6a m1 m X HK HF)
              ltac:(unfold IB_FRAME6a, Callee6a.AM_STK, TFB_FRAME6a, BT_FRAME6a in *; lia)
              ltac:(lia) (fi_rt m1 m X HF) (fi_mi m1 m X HF)
              ltac:(unfold stk_shz0; apply (stk_sub m1 m X (SP - 16)); [exact HF | unfold Callee6a.AM_STK, TFB_FRAME6a, BT_FRAME6a; lia | lia | unfold Callee6a.AM_STK; lia])
              P10 P1 P2 (tfa_rI HH)
              ltac:(apply rng_frame; unfold IB_FRAME6a, Callee6a.AM_STK, TFB_FRAME6a, BT_FRAME6a; lia)
              (tfa_rS HH) (tfa_rSs HH) (tfa_wS HH))
    as (R & m' & Hms & HB' & _ & Hfr).
  pose proof (BR_out _ _ _ _ _ _ _ _ _ _ _ HB') as (_ & _ & _ & _ & Hag & _).
  pose proof (BtA_23.grows_of RNG _ _ _ _ _ _ Hms) as HG.
  pose proof (trees_rod_clearA_agree _ m m' HRC Hag (fmin_mapped IB_FRAME6a m1 m X HK HF)) as HRC'.
  destruct (callee_after _ m1 m m' X (init_block X) HF (fmin_gc IB_FRAME6a HK) (fmin_off IB_FRAME6a HK) HB' HRC' HG)
    as (HF' & _ & HC).
  exists R, m'. split; [exact Hms|]. split; [exact HF'|].
  split; [exact (BtA_26.heap_keep AHEAPa CI HFH L RNG st LB m m' _ HAH Hag HG (fmin_client IB_FRAME6a HK))|].
  split; [intros v Hv; exact (tm_keepA _ m m' v Hag (tm_out_fmin IB_FRAME6a HK) Hv)|].
  split; [exact HC | exact Hfr].
Qed.

(* ---------------- send_tree ---------------- *)
Lemma call_stA : forall regs m1 m X t mc (ra' : word),
  FI m1 m X -> AHEAPa L RNG st LB m -> ret_ok ra' ->
  (t = TL \/ t = TD) -> 0 <= mc /\ mc + 1 < tsize t ->
  (forall i, 0 <= i <= mc -> 0 <= Len X t i <= 15) ->
  (forall i, 0 <= i < tsize t -> 0 <= arr_get (tree_dl X t) i < 65536) ->
  (forall c, 0 <= c < 19 -> 0 <= arr_get (ds_bl_tree_fc X) c < 2 ^ 15) ->
  (forall c, 0 <= c < 19 -> 0 <= arr_get (ds_bl_tree_dl X) c < 16) ->
  BINV PBL X -> RefSendTree4.send_tree_safe PBL X t mc ->
  getr regs 10 = zw S -> getr regs 11 = zw (S + toff t) -> getr regs 12 = zw mc -> getr regs 2 = zw SP ->
  getr regs 1 = ra' ->
  exists R m',
    mstepsF s6a_segs RNG (mkst regs (zw A6A_SEND_TREE) m s6a_rom) (mkst R ra' m' s6a_rom)
    /\ FI m1 m' (send_tree X t mc) /\ AHEAPa L RNG st LB m'
    /\ (forall v, cell s6a_segs m (p_strm p + 88) 4 v -> cell s6a_segs m' (p_strm p + 88) 4 v)
    /\ (forall a w v, cell s6a_segs m a w v -> SP <= a -> a + Z.of_nat w <= sp -> cell s6a_segs m' a w v)
    /\ getr R 2 = getr regs 2
    /\ (forall r : reg, reg_in r ST_CLOB6a = false -> getr R r = getr regs r).
Proof using HFH HLb HST HUB.
  intros regs m1 m X t mc ra' HF HAH Hret' Ht Hmc Hlen' Hdl Hbc Hbl HBI Hsafe P10 P11 P12 P2 P1.
  pose proof tf_facts as (SH1 & SH2 & SP1 & _ & _ & _ & _ & HPBL). pose proof HF as (HB & HRC & _).
  assert (HK : 0 <= ST_FRAME6a <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TreesApiF6a.BT_FRAME6a) by (unfold ST_FRAME6a, BT_FRAME6a; lia).
  destruct (HST RNG (Fmin S PB PBL SP ST_FRAME6a) m m S p PBL X ra' SP t mc regs Hret'
              (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.TrStored6u.BRH_min F S p PBL SP ST_FRAME6a HLb) (fmin_cf ST_FRAME6a m1 m X HK HF)
              (BR_selfA _ _ _ _ _ _ _ _ HB) Ht Hmc Hlen' Hdl Hbc Hbl HBI HPBL HUB Hsafe
              (fi_sb m1 m X HF) (fi_shzS m1 m X HF) (fi_shzP m1 m X HF) (tfa_amS HH) (tfa_amP HH)
              ltac:(unfold ST_FRAME6a, TFB_FRAME6a, BT_FRAME6a in *; lia) ltac:(lia)
              P10 P11 P12 P2 P1 (tfa_rI HH)
              ltac:(apply rng_frame; unfold ST_FRAME6a, TFB_FRAME6a, BT_FRAME6a; lia)
              (tfa_rS HH) (tfa_rSs HH) (tfa_rP HH) (tfa_rPs HH))
    as (R & m' & Hms & HB' & Q2 & Hfr).
  pose proof (BR_out _ _ _ _ _ _ _ _ _ _ _ HB') as (_ & _ & _ & _ & Hag & _).
  pose proof (BtA_23.grows_of RNG _ _ _ _ _ _ Hms) as HG.
  pose proof (trees_rod_clearA_agree _ m m' HRC Hag (fmin_mapped ST_FRAME6a m1 m X HK HF)) as HRC'.
  destruct (callee_after _ m1 m m' X (send_tree X t mc) HF (fmin_gc ST_FRAME6a HK) (fmin_off ST_FRAME6a HK) HB' HRC' HG)
    as (HF' & _ & HC).
  exists R, m'. split; [exact Hms|]. split; [exact HF'|].
  split; [exact (BtA_26.heap_keep AHEAPa CI HFH L RNG st LB m m' _ HAH Hag HG (fmin_client ST_FRAME6a HK))|].
  split; [intros v Hv; exact (tm_keepA _ m m' v Hag (tm_out_fmin ST_FRAME6a HK) Hv)|].
  split; [exact HC|]. split; [exact Q2 | exact Hfr].
Qed.

(* ---------------- compress_block (the dynamic or the static trees) ---------------- *)
Lemma call_cbA : forall regs m1 m X LT DT lfc ldl dfc ddl (ra' : word),
  FI m1 m X -> AHEAPa L RNG st LB m -> ret_ok ra' ->
  compress_block_ok PBL X lfc ldl dfc ddl ->
  (forall m'' s', BR6a (Fmin S PB PBL SP CB_FRAME6a) m S p PBL m'' s' ->
     (forall t, tree_fc s' t = tree_fc X t) -> (forall t, tree_dl s' t = tree_dl X t) -> trees_rod_clearA m'' ->
     cells s6a_segs m'' LT 4 2 286 (arr_get lfc) /\ cells s6a_segs m'' (LT + 2) 4 2 286 (arr_get ldl)
     /\ cells s6a_segs m'' DT 4 2 30 (arr_get dfc) /\ cells s6a_segs m'' (DT + 2) 4 2 30 (arr_get ddl)) ->
  0 <= LT /\ LT + 1144 <= 2 ^ 63 -> 0 <= DT /\ DT + 120 <= 2 ^ 63 ->
  0 <= ds_sym_next X /\ ds_sym_next X + 3 < 2 ^ 31 -> 0 <= ds_lit_bufsize X < 2 ^ 32 ->
  0 < LT /\ LT mod 2 = 0 -> 0 < DT /\ DT mod 2 = 0 ->
  (forall i, 0 <= i < 286 -> 0 <= arr_get lfc i < 2 ^ 15) -> (forall i, 0 <= i < 30 -> 0 <= arr_get dfc i < 2 ^ 15) ->
  shz0 s6a_segs m LT 1144 -> shz0 s6a_segs m DT 120 -> amem_rng LT 1144 -> amem_rng DT 120 ->
  rng RNG (shadow_of LT) (Z.of_nat (nshz LT 1144)) -> rng RNG (shadow_of DT) (Z.of_nat (nshz DT 120)) ->
  rng RNG LT 1144 -> rng RNG DT 120 ->
  getr regs 10 = zw S -> getr regs 11 = zw LT -> getr regs 12 = zw DT -> getr regs 2 = zw SP -> getr regs 1 = ra' ->
  exists R m',
    mstepsF s6a_segs RNG (mkst regs (zw A6A_COMPRESS_BLOCK) m s6a_rom) (mkst R ra' m' s6a_rom)
    /\ FI m1 m' (compress_block X lfc ldl dfc ddl) /\ AHEAPa L RNG st LB m'
    /\ (forall v, cell s6a_segs m (p_strm p + 88) 4 v -> cell s6a_segs m' (p_strm p + 88) 4 v)
    /\ (forall a w v, cell s6a_segs m a w v -> SP <= a -> a + Z.of_nat w <= sp -> cell s6a_segs m' a w v)
    /\ getr R 2 = getr regs 2
    /\ (forall r : reg, reg_in r CB_CLOB6a = false -> getr R r = getr regs r).
Proof using HCB HFH HLb HUB.
  intros regs m1 m X LT DT lfc ldl dfc ddl ra' HF HAH Hret' Hok HT HLT HDT Hsn HLB Hlt2 Hdt2 Hl15 Hd15
    ZL ZD AL AD RLs RDs RL RD P10 P11 P12 P2 P1.
  pose proof tf_facts as (SH1 & SH2 & SP1 & _ & _ & _ & _ & HPBL). pose proof HF as (HB & HRC & _).
  assert (HK : 0 <= CB_FRAME6a <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TreesApiF6a.BT_FRAME6a) by (unfold CB_FRAME6a, BT_FRAME6a; lia).
  destruct (HCB RNG (Fmin S PB PBL SP CB_FRAME6a) m m S p PBL X ra' SP LT DT lfc ldl dfc ddl regs Hret'
              (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.TrStored6u.BRH_min F S p PBL SP CB_FRAME6a HLb) (fmin_cf CB_FRAME6a m1 m X HK HF)
              (BR_selfA _ _ _ _ _ _ _ _ HB) HRC Hok HT HLT HDT Hsn HLB HPBL (ubt_S8 _ _ HUB) (ubt_pb1 _ _ HUB)
              Hlt2 Hdt2 Hl15 Hd15
              (fi_sb m1 m X HF) (fi_shzS m1 m X HF) (fi_shzP m1 m X HF) (tfa_amS HH) (tfa_amP HH) (fi_tab m1 m X HF)
              ZL ZD AL AD
              ltac:(unfold CB_FRAME6a, TFB_FRAME6a, BT_FRAME6a in *; lia) ltac:(lia)
              P10 P11 P12 P2 P1 (tfa_rI HH)
              ltac:(apply rng_frame; unfold CB_FRAME6a, TFB_FRAME6a, BT_FRAME6a; lia)
              (tfa_rS HH) (tfa_rSs HH) (tfa_rP HH) (tfa_rPs HH) (tfa_rT HH) RLs RDs RL RD)
    as (R & m' & Hms & HB' & HRC' & Q2 & Hfr).
  pose proof (BR_out _ _ _ _ _ _ _ _ _ _ _ HB') as (_ & _ & _ & _ & Hag & _).
  pose proof (BtA_23.grows_of RNG _ _ _ _ _ _ Hms) as HG.
  destruct (callee_after _ m1 m m' X _ HF (fmin_gc CB_FRAME6a HK) (fmin_off CB_FRAME6a HK) HB' HRC' HG)
    as (HF' & _ & HC).
  exists R, m'. split; [exact Hms|]. split; [exact HF'|].
  split; [exact (BtA_26.heap_keep AHEAPa CI HFH L RNG st LB m m' _ HAH Hag HG (fmin_client CB_FRAME6a HK))|].
  split; [intros v Hv; exact (tm_keepA _ m m' v Hag (tm_out_fmin CB_FRAME6a HK) Hv)|].
  split; [exact HC|]. split; [exact Q2 | exact Hfr].
Qed.

(* ---------------- _tr_stored_block ---------------- *)
Lemma tsb_srcA : forall m1 m X K, FI m1 m X -> 0 <= K <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TreesApiF6a.BT_FRAME6a -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_window X = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_window ds -> (len <> 0 -> buf <> None) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TrStoredApi6a.tsb_src6a (Fmin S PB PBL SP K) m p X buf bufp len.
Proof using HH.
  intros m1 m X K HF HK EW Hb Hnz. rewrite EW.
  destruct (TfA_1.fi_all F mem0 mem S p PBL sp L LB m1 m X HF) as (HAG & HG).
  pose proof (tfa_src HH) as Hsrc. unfold fb_src6a in Hsrc. pose proof (tfa_len HH) as HL0.
  destruct buf as [off|]; [| exfalso; exact (Hb Hnz eq_refl)].
  destruct Hsrc as (Hbp & _ & Hrest). destruct (Hrest Hnz) as (Ho & Hoff & Hcells & Hbytes & Hw1 & Hw2 & Hdisj & Hshz & Hrw).
  assert (DG : disj_franges GALL (p_window p) (arr_len (ds_window ds))).
  { intros x Hx [Hin|Hin].
    - pose proof Hcf as (_ & HFf & _). apply (Hdisj x Hx). apply HFf. unfold TFB_FRAME6a, BT_FRAME6a in *. lia.
    - exact (Hdisj x Hx (TfA_1.gfb_F _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HH x Hin)). }
  assert (WF : p_window p + arr_len (ds_window ds) <= ABase.al_fake L
               \/ ABase.al_fake L + AFake_iface.FAKESZ <= p_window p).
  { destruct (Z_le_gt_dec (p_window p + arr_len (ds_window ds)) (ABase.al_fake L)); [left; lia|].
    destruct (Z_le_gt_dec (ABase.al_fake L + AFake_iface.FAKESZ) (p_window p)); [right; lia|].
    exfalso. apply (Hdisj (Z.max (p_window p) (ABase.al_fake L))); [lia|].
    apply (tfa_fk HH). unfold fake_out. cbn [in_franges]. left. unfold AFake_iface.FAKESZ in *. lia. }
  exists off. split; [reflexivity|]. split; [exact Hbp|]. split; [exact Ho|]. split; [exact Hoff|].
  split; [apply (cells_agree_out s6a_segs GALL mem m); [exact HAG | intros x Hx; apply DG; lia | cbn; lia | lia | lia | exact Hcells]|].
  split; [exact Hbytes|]. split; [exact Hw1|]. split; [exact Hw2|].
  split; [intros x Hx Hin; exact (DG x Hx (TfA_1.gfb_gall _ _ _ _ _ x (fmin_gfb K HK x Hin)))|].
  split.
  { apply (shz0_agree s6a_segs GALL mem m _ _ HAG); [|exact Hshz].
    apply (TfA_1.gall_disj_sh _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HH); [| lia | exact WF].
    destruct Hrw as (Ha & _). unfold amem_rng in *. lia. }
  destruct Hrw as (Ha & RLO & RHI & H1 & H2 & H3 & H4 & H4' & H5).
  split; [exact Ha|]. exists RLO, RHI. repeat (split; [assumption|]).
  unfold ShadowWrA.shw in *. eapply Frame.wr_at_transport; [exact H5|]. apply ShadowKitA.wmono_grow. exact HG.
Qed.

(** TreesApiF6a r9's buffer premise (conditional on buf) at the stored path, which has buf *)
Lemma rb_someA : forall {A : Type} (o : option A) (P : Prop), match o with None => True | Some _ => P end -> o <> None -> P.
Proof using . intros A o P H N. destruct o as [a|]; [exact H| contradiction N; reflexivity]. Qed.

Lemma call_tsbA : forall regs m1 m X (ra' : word),
  FI m1 m X -> AHEAPa L RNG st LB m -> BINV PBL X -> ds_pending (tr_stored_block X buf len last) <= PBL ->
  ds_window X = ds_window ds -> (len <> 0 -> buf <> None) -> ret_ok ra' ->
  getr regs 10 = zw S -> getr regs 11 = zw bufp -> getr regs 12 = zw len -> getr regs 13 = zw last ->
  getr regs 2 = zw SP -> getr regs 1 = ra' ->
  exists R m',
    mstepsF s6a_segs RNG (mkst regs (zw A6A_TR_STORED_BLOCK) m s6a_rom) (mkst R ra' m' s6a_rom)
    /\ FI m1 m' (tr_stored_block X buf len last) /\ AHEAPa L RNG st LB m'
    /\ (forall v, cell s6a_segs m (p_strm p + 88) 4 v -> cell s6a_segs m' (p_strm p + 88) 4 v)
    /\ (forall a w v, cell s6a_segs m a w v -> SP <= a -> a + Z.of_nat w <= sp -> cell s6a_segs m' a w v)
    /\ (forall r : reg, reg_in r SB_CLOB6a = false -> getr R r = getr regs r).
Proof using HAC HFH HLb HTSB HUB.
  intros regs m1 m X ra' HF HAH HBI Hroom EW Hb Hret' P10 P11 P12 P13 P2 P1.
  pose proof tf_facts as (SH1 & SH2 & SP1 & _ & _ & _ & _ & HPBL). pose proof HF as (HB & HRC & _).
  assert (HK : 0 <= SB_FRAME6a + Callee6a.AM_STK <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TreesApiF6a.BT_FRAME6a) by (unfold SB_FRAME6a, Callee6a.AM_STK, BT_FRAME6a; lia).
  destruct (HTSB RNG (Fmin S PB PBL SP (SB_FRAME6a + Callee6a.AM_STK)) m m S p PBL X ra' regs SP buf bufp len last HAC
              (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.TrStored6u.BRH_min F S p PBL SP _ HLb)
              ltac:(unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.TrStored6u.Fmin; apply sub_franges_here; pose proof HLb as (HS1 & _); unfold dsl_SIZE in *; lia)
              Hret' (BR_selfA _ _ _ _ _ _ _ _ HB) HBI Hroom
              (tfa_last HH) (tfa_len HH) HPBL (fmin_cf _ m1 m X HK HF) (fmin_noimg _ HK)
              (tsb_srcA m1 m X _ HF HK EW Hb) HUB (fi_rt m1 m X HF) (fi_mi m1 m X HF)
              (fi_shzS m1 m X HF) (fi_shzP m1 m X HF) (tfa_amS HH) (tfa_amP HH) (fi_rwP m1 m X HF)
              ltac:(unfold stk_shz0; apply (stk_sub m1 m X (SP - SB_FRAME6a)); [exact HF | unfold SB_FRAME6a, Callee6a.AM_STK, TFB_FRAME6a, BT_FRAME6a; lia | unfold SB_FRAME6a; lia | unfold Callee6a.AM_STK; lia])
              ltac:(unfold SB_FRAME6a, Callee6a.AM_STK, TFB_FRAME6a, BT_FRAME6a in *; lia) ltac:(lia)
              P10 P11 P12 P13 P2 P1 (tfa_rI HH)
              ltac:(apply rng_frame; unfold SB_FRAME6a, Callee6a.AM_STK, TFB_FRAME6a, BT_FRAME6a; lia)
              (tfa_rS HH) (tfa_rSs HH) (tfa_rP HH) (tfa_wP HH) (fun NZ => rb_someA buf _ (tfa_rB HH) (Hb NZ) NZ))
    as (R & m' & Hms & HB' & _ & Hfr).
  pose proof (BR_out _ _ _ _ _ _ _ _ _ _ _ HB') as (_ & _ & _ & _ & Hag & _).
  pose proof (BtA_23.grows_of RNG _ _ _ _ _ _ Hms) as HG.
  pose proof (trees_rod_clearA_agree _ m m' HRC Hag (fmin_mapped _ m1 m X HK HF)) as HRC'.
  destruct (callee_after _ m1 m m' X _ HF (fmin_gc _ HK) (fmin_off _ HK) HB' HRC' HG) as (HF' & _ & HC).
  exists R, m'. split; [exact Hms|]. split; [exact HF'|].
  split; [exact (BtA_26.heap_keep AHEAPa CI HFH L RNG st LB m m' _ HAH Hag HG (fmin_client _ HK))|].
  split; [intros v Hv; exact (tm_keepA _ m m' v Hag (tm_out_fmin _ HK) Hv)|].
  split; [exact HC | exact Hfr].
Qed.

(* ---------------- build_tree: also the fake region and its shadow ---------------- *)
Definition Fbt : franges := Fmin S PB PBL SP BT_FRAME6a ++ fake_out L.

Lemma fbt_gfb : forall x, in_franges Fbt x -> in_franges GFB x.
Proof using .
  intros x Hx. unfold Fbt in Hx. apply BtA_25.in_franges_app in Hx. destruct Hx as [Hx|Hx].
  - exact (fmin_gfb BT_FRAME6a ltac:(unfold BT_FRAME6a; lia) x Hx).
  - unfold TfA_1.GFB. apply BtA_25.in_franges_app. right. exact Hx.
Qed.

Lemma fbt_off : forall x, in_franges Fbt x -> ~ (SP <= x < sp).
Proof using HH.
  intros x Hx. unfold Fbt in Hx. apply BtA_25.in_franges_app in Hx. destruct Hx as [Hx|Hx].
  - exact (fmin_off BT_FRAME6a ltac:(unfold BT_FRAME6a; lia) x Hx).
  - pose proof (TfA_1.tf_fake_place _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HH) as FP. pose proof tf_facts as (SH1 & SH2 & SP1 & _).
    pose proof ATOP_range as AR. unfold ATOP_MIN, ATOP_MAX in AR.
    unfold fake_out in Hx. cbn [in_franges] in Hx. rewrite shadow_of_div in Hx.
    unfold AFake_iface.FAKESZ, TFB_FRAME6a, BT_FRAME6a, HIGHMEM_LO in *. change (2 ^ 3) with 8 in Hx.
    Z.div_mod_to_equations. lia.
Qed.

Lemma fbt_noimg : forall x, in_franges Fbt x -> ~ (IMG6A_LO <= x < IMG6A_HI).
Proof using HH. intros x Hx. exact (TfA_1.gfb_noimg _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HH x (fbt_gfb x Hx)). Qed.

(* F4 (r10): strm->data_type lies in a live block of LB (tfa_lT) and apart from the state, so build_tree's keep
   (build_tree_run6aF r8) keeps its cell, wherever it lies with respect to the fake region *)
Lemma tm_keep_bt : forall m m' v, FrameA.fk_keep_out [(S, dsl_SIZE)] LB m m' ->
  cell s6a_segs m (p_strm p + 88) 4 v -> cell s6a_segs m' (p_strm p + 88) 4 v.
Proof using HH.
  intros m m' v HK Hv.
  pose proof (TfA_1.tf_ranges _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HH) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & HfT & _).
  destruct (tfa_lT HH) as (b & Hb & B1 & B2).
  pose proof (tfa_strm HH) as (_ & T1 & T2 & _).
  apply (cell_agree_out s6a_segs (BtKeepA.rng_out (p_strm p + 88) 4) m m' _ 4 v);
    [| exact (BtKeepA.rng_out_disj _ _) | lia | cbn; lia | exact Hv].
  apply (BtKeepA.fk_out_rng _ LB m m' _ _ HK); [lia | lia |].
  intros x Hx. split.
  - cbn [in_franges]. unfold dsl_SIZE in *. lia.
  - left. exists b. split; [exact Hb | lia].
Qed.

Lemma call_btA : forall regs m1 m X tt (ra' : word),
  FI m1 m X -> AHEAPa L RNG st LB m -> GenBitlenModel.bt_safe X tt -> ret_ok ra' ->
  getr regs 10 = zw S -> getr regs 11 = zw (S + dsc_off tt) -> getr regs 2 = zw SP -> getr regs 1 = ra' ->
  getr regs 4 = zw RATP_A ->
  exists R m',
    mstepsF s6a_segs RNG (mkst regs (zw A6A_BUILD_TREE) m s6a_rom) (mkst R ra' m' s6a_rom)
    /\ FI m1 m' (build_tree X tt) /\ AHEAPa L RNG st LB m'
    /\ (forall v, cell s6a_segs m (p_strm p + 88) 4 v -> cell s6a_segs m' (p_strm p + 88) 4 v)
    /\ (forall a w v, cell s6a_segs m a w v -> SP <= a -> a + Z.of_nat w <= sp -> cell s6a_segs m' a w v)
    /\ getr R 2 = getr regs 2
    /\ (forall r : reg, reg_in r BT_CLOB6a = false -> getr R r = getr regs r).
Proof using HAM HBT HFR HLb HSM HUB.
  intros regs m1 m X tt ra' HF HAH HS Hret' P10 P11 P2 P1 P4.
  pose proof tf_facts as (SH1 & SH2 & SP1 & _ & _ & HfS & HfP & HPBL). pose proof HF as (HB & HRC & _ & MF & _).
  assert (HCF : call_frame Fbt m S PB PBL SP BT_FRAME6a).
  { pose proof (fmin_cf BT_FRAME6a m1 m X ltac:(unfold BT_FRAME6a; lia) HF) as (A1 & A2 & A3 & A4 & A5).
    split; [exact A1|]. split; [intros x Hx; apply BtA_25.in_franges_app; left; exact (A2 x Hx)|].
    split; [exact A3|]. split; [exact A4 | exact A5]. }
  assert (HSW : stk_shw s6a_segs m SP BT_FRAME6a).
  { pose proof (fi_stw m1 m X HF) as (W0 & W1 & W2). unfold stk_shw, ShadowWrA.shw.
    replace (SP - BT_FRAME6a) with (sp - TFB_FRAME6a) by (unfold TFB_FRAME6a; lia).
    assert (LE : Z.of_nat (nshz (sp - TFB_FRAME6a) BT_FRAME6a) <= Z.of_nat (nshz (sp - TFB_FRAME6a) TFB_FRAME6a)).
    { unfold nshz. rewrite !Z.shiftr_div_pow2 by (unfold TFB_FRAME6a, BT_FRAME6a, HIGHMEM_LO in *; lia).
      change (2 ^ 3) with 8. unfold TFB_FRAME6a, BT_FRAME6a, HIGHMEM_LO in *.
      rewrite !Z2Nat.id by (Z.div_mod_to_equations; lia). Z.div_mod_to_equations. lia. }
    split; [exact W0|]. split; [lia|]. intros i Hi. apply W2. lia. }
  assert (HRFs : rng RNG (shadow_of (SP - BT_FRAME6a)) (Z.of_nat (nshz (SP - BT_FRAME6a) BT_FRAME6a))).
  { replace (SP - BT_FRAME6a) with (sp - TFB_FRAME6a) by (unfold TFB_FRAME6a; lia).
    eapply rng_sub; [exact (tfa_rFs HH) | lia|].
    unfold nshz. rewrite !Z.shiftr_div_pow2 by (unfold TFB_FRAME6a, BT_FRAME6a, HIGHMEM_LO in *; lia).
    change (2 ^ 3) with 8. unfold TFB_FRAME6a, BT_FRAME6a, HIGHMEM_LO in *.
    rewrite !Z2Nat.id by (Z.div_mod_to_equations; lia). Z.div_mod_to_equations. lia. }
  destruct (HBT RNG L st LB Fbt m m S p PBL X ra' SP tt regs HSM HFR HAM
              (BRH_app _ _ _ _ _ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.TrStored6u.BRH_min F S p PBL SP BT_FRAME6a HLb))
              ltac:(intros x Hx; apply BtA_25.in_franges_app; left; exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.TrStored6u.Fmin_S _ _ _ _ _ x Hx))
              Hret' (ubt_S8 _ _ HUB) (BR_selfA _ _ _ _ _ _ _ _ HB) HRC HS HCF P10 P11 P2 P1 HAH
              ltac:(intros x Hx; unfold Fbt; apply BtA_25.in_franges_app; right; exact Hx)
              (tfa_sf HH) (tfa_pf HH) (tfa_fkb HH) P4 (tfa_lS HH) (tfa_lbk HH)
              (fi_rt m1 m X HF) (fi_mi m1 m X HF) (fi_sb m1 m X HF) (fi_shzS m1 m X HF) (tfa_amS HH) (fi_rwS m1 m X HF) (fi_tab m1 m X HF)
              ltac:(unfold stk_shz0; apply (stk_sub m1 m X SP); [exact HF | unfold TFB_FRAME6a; lia | lia | unfold BT_FRAME6a; lia])
              HSW fbt_noimg (tfa_amP HH)
              ltac:(pose proof (tfa_amF HH) as AF; unfold amem_rng, TFB_FRAME6a, BT_FRAME6a, SHB, HIGHMEM_LO in *; lia)
              ltac:(unfold TFB_FRAME6a in SP1; lia) ltac:(pose proof (tfa_sp2 HH); lia)
              (tfa_rI HH) ltac:(apply rng_frame; unfold TFB_FRAME6a, BT_FRAME6a; lia) HRFs
              (tfa_rS HH) (tfa_rSs HH) (tfa_wS HH) (tfa_afk HH) (tfa_rT HH) (tfa_rD HH))
    as (R & m' & Hms & HB' & HRC' & HAH' & HKB & _ & Q2 & Hfr).
  pose proof (BtA_23.grows_of RNG _ _ _ _ _ _ Hms) as HG.
  assert (HKC : FrameA.fk_keep_out GC LB m m').
  { apply (BtKeepA.fk_out_weaken _ _ LB m m' HKB). intros x Hx. unfold TfA_1.GC. cbn [in_franges] in Hx |- *.
    left. lia. }
  destruct (callee_afterK Fbt m1 m m' X _ HF fbt_gfb fbt_off HB' HRC' HG HKC) as (HF' & _ & HC).
  exists R, m'. split; [exact Hms|]. split; [exact HF'|]. split; [exact HAH'|].
  split; [intros v Hv; exact (tm_keep_bt m m' v HKB Hv)|].
  split; [exact HC|]. split; [exact Q2 | exact Hfr].
Qed.

End Walk.
End Asm.
End FXG.
