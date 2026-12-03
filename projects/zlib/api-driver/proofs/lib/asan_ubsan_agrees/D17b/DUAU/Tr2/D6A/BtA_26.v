(*                                (                  ,                    ;                      ,                     ; AU r2
   = the ASan+UBSan pin, lps         ): D17b/DUAU/Tr2/D6A/BtA_26.v by the 11-15 BOTH ROUTE from the unreplayed       text
   D17b/Both/D6A/BtA_26.v md5                                  (five-pattern guard OK):                                      +
                  , then                +                 (                  ). Dis compare (                  ): build_tree
   (8372 / 8372 bytes) and pqdownheap (1260 / 1260) are EQUAL (symbolic) on the AU r2 pin and the 11-15 Both 17b asan-ubsan
   build; __asan_stack_malloc_1 EQUAL (         's compare). port_r4: defl/both/port-bt*.tsv; retarget_r5 over the      AddrAU.
   Hand edits after the port: none. Symbol plus offset only. *)
(*                                    (                   rule;                      ): the 11-15 decimal values retarget_r5 leaves, by AddrAU names in the placed ASan twin's spellings: 2 x the 11-15 img_hi. The u16 bounds `< 65536` stay. *)
(*            (shared C5               , rules                ):                           ,                 11-15 text                        (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* seat G (           , subagent of           ), the both layer: the NON-WALK part of D6A/BtA_26.v after the split by name (          's       , printed clock          ;             's split rule, board       ): the twelve units before Section Main (the small facts, BR_winX, and Section Asm's heap_keep, acr_stack, acr_stack_sh, acr_block, acr_fake_sh), names unchanged. The assembly (Section Main) is in Both/D6A/BtA_26W.v. Made by                          from the ASan text and by                          the Require lines of bound texts take `.Both.`; ONE sentence the template does not have as such, `Require FrameHeapA BtA_25.` (the template names the two in one sentence with five walk texts, which went to the W part); and ONE number re-ported in two statements: the image's top, the ASan image's AddrA.img_hi there, is Both/DUA/AddrA.img_hi here (                                values named, symbol plus offset only; in this AU port AddrAU.img_hi,    ) in cell1_byte and wr_at_mapped. The comments below are the ASan text's. *)
(* reloc14 a6cc2c35663157ae94140b6f690ec5ca *)
(*         (ASan trees.c,          ): build_tree on the dsl ASan image, part 26: the assembly. The head (BtA_24), the
   stack_malloc call (stack_malloc_run6aPFk 1), the frame selection (BtA_24), the walk (BtA_23, with F widened by the
   frame's shadow), the epilogue (BtA_20) and the heap predicate (FrameHeapA.aheap_frame_a, fake_release_a), against
   TreesApiF6a.build_tree_run6aF with the r6 premises asked of unit-d (aheap_frame_a; the pending buffer, the frame
   window and the fake region in the client windows). F4 (         , build_tree_run6aF r8): call_phase also gives the
   keep of the live blocks up to +0x74 (the head's stack stores, stack_malloc's fk_keep) and the fresh frame's
   placement apart from them, which the two paths turn into the post's fk_keep_out. NEW. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import
  SymEx2Expr SymEx2 SymEx2Tac MemRel DSLayout BitsLib BuildTreeLib TreesRod MemFill.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface DeflateState Trees TreeModel SendModel GenBitlenModel
  CompressModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Mem Frame Step CellBridge Cells.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AFake_iface. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import RTlsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowWrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require DAUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require ShadowKitA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DKBase6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TreesApi6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TrApi6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import RtCellsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Callee6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import CalleeF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import CalleeFk6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DeflKitA6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TreesRod6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TrInitApi6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import FrameA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import BtFrameFk6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TreesRodA6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TreesApiF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowE1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowSym.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require FrameHeapA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require BtA_25.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require BtKeepA.
Import ListNotations.
Local Open Scope Z_scope.
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.
Context {rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.runConstT}.

Local Abbreviation FKBa c F := (ABase.mkABlock (ABase.ABFake c) F (AFake_iface.fk_fsize c)).

(* ---------------- small facts ---------------- *)
Lemma cell1_byte : forall m a, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m a 1 0 -> AddrAU.img_hi <= a < 2 ^ 64 -> m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw a) = Some (Z_to_bv 8 0).
Proof using.
  intros m a H Ha. unfold cell in H. rewrite Mem.rdn_unfold in H.
  destruct (Mem.mrd s6a_segs m (zw a)) as [b|] eqn:E; [|discriminate].
  cbn in H. injection H as Hb. subst b.
  change s6a_segs with DAUImg.psegs in E. rewrite DAUImg.ref_mrd_overlay in E; [exact E|].
  right. rewrite u_zw_small by lia. lia.
Qed.

Lemma wr_at_mapped : forall m a n, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wr_at OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m a n -> AddrAU.img_hi <= a -> a + n <= 2 ^ 64 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.mapped m a n.
Proof using.
  intros m a n (H0 & H1 & H) Ha Hn x Hx. specialize (H (bv_unsigned x - a) ltac:(lia)).
  replace (Mem.wa (a + (bv_unsigned x - a))) with x in H.
  - change s6a_segs with DAUImg.psegs in H. rewrite DAUImg.ref_wview_overlay in H; [exact H|].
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

(* BR across a change inside F that misses the state and the pending buffer (BtA_11.BR_win, its F explicit) *)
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

(* the heap predicate across writes to client ranges *)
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

(* the client ranges build_tree writes: the real stack, the shadow of the real stack, a live block (the state, the
   fake frame), the shadow of a live fake frame *)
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
