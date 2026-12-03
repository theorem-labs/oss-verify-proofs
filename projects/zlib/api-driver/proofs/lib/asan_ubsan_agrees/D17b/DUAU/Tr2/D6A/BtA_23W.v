(*                                 (                      ;            row D6A/BtA_23W, writer           ; briefs            
                                 and                 ): an EDITION of             's           port
   zc4/tree D6A/BtA_23W.v md5                                  (the Both route and the     notes are below, unchanged).
   My changes, nothing else:
   - comments only: four absolute addresses renamed as the 11-15 Both build's symbol + offset (the note below);
   - Proof using pins (           ) on ww_disj, w0_shb, SDA_rngA, EXP_rngW, slen_posA and bt_walkA: the sets rocq
     recorded for the port (its .aux context_used), so every statement is SAME (Check @ + Print compare,
                     ).
   r17 decscan: five u16 bounds (values, kept). Hand grep of the two 11-15 image bounds: none. Replay patterns: none.
   Speed: the port builds in 12.76 s user (my round a1); one sentence over 2 s, bt_walkA's Qed (the kernel check of the
   whole composed walk): a SLOW ENGINE row, no speed edit. *)
(*                                (                  ,                    ;                      ,                     ; AU r2
   = the ASan+UBSan pin, lps         ): D17b/DUAU/Tr2/D6A/BtA_23W.v by the 11-15 BOTH ROUTE from the unreplayed       text
   D17b/Both/D6A/BtA_23W.v md5                                  (five-pattern guard OK):                                      +
                  , then                +                 (                  ). Dis compare (                  ): build_tree
   (8372 / 8372 bytes) and pqdownheap (1260 / 1260) are EQUAL (symbolic) on the AU r2 pin and the 11-15 Both 17b asan-ubsan
   build; __asan_stack_malloc_1 EQUAL (         's compare). port_r4: defl/both/port-bt*.tsv; retarget_r5 over the      AddrAU.
   Hand edits after the port: relabel data check: 11-15 static_bl_desc+0x20 (l.138) -> (AddrAU.d_static_bl_desc + 0x20): 0x20 < 64; 11-15 extra_blbits+0x4c
   (l.140) -> (AddrAU.d_extra_blbits + 0x4c): 0x4c < 128; both off < the symbol's AddrAU dz_ size (inside the object) and the 8
   bytes there EQUAL on both images (                 ,       ); the AU layout keeps the 11-15 spacing; AUTO 11-15 static_l_desc+0x0 ->
   AddrAU.d_static_l_desc, 11-15 extra_lbits+0x0 -> AddrAU.d_extra_lbits. Symbol plus offset only. *)
(*                                 (           , symbol plus offset only, comments too;             's                          +           , run by            as its copy                                ): 4 absolute address(es) in the comments renamed as the 11-15 Both build's symbol + offset (ELF symbol table, sized symbols only); code unchanged. *)
(*                                    (                   rule;                      ): the 11-15 decimal values retarget_r5 leaves, by AddrAU names in the placed ASan twin's spellings: 1 x the 11-15 image range; 1 x the 11-15 img_hi; 1 x the 11-15 shadow of static_l_desc; 1 x the 11-15 shadow of _dist_code. The u16 bounds `< 65536` stay. *)
(*            (shared C5               , rules                ):                            ,                 11-15 text                         (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*                             (      ): over                                                           4 border Require(s) re-pointed at the twin's D17b/ texts, 10 line(s) changed; nothing else differs *)
(* seat G (           , subagent of           ), the both image: build_tree, part 23, the WALK half of D6A/BtA_23.v after the split by name (the non-walk half is the laid Both/D6A/BtA_23.v): the walk from the frame's header (f + 0xa8, either frame) to the epilogue (f + 0x1830) as one lemma against the model's build_tree (bt_walkA), composed from the both blocks: parts 1, 3, 4, 9, 10 (the main loop's parts 5, 6, 7 are inside part 9),       's parts 22, 11, 12, 15, 16, 17 and       's part 21; WRITTEN from the ASan text's composition with what the both code changes. What the both code changes: pqdownheap is CALLED (three call sites): the callee's contract, which parts 4, 5, 7 and 9 take as a Section hypothesis, is GIVEN here: parts 4 and 9 get Both/D6A/PqDownHeapB6aW's theorem, with the call's sp SPq and the shadow base's cells kept across the walk's writes (w0_shb); the both build_tree does not call __asan_memset: bl_count is zeroed inline (part 11), so there is ONE write summary WW, without memset's window and with pqdownheap's frame window and the spills (sa - 192, 568), and the premises and the post on memset's window are gone; the blocks re-base their invariant where they write spills (parts 22, 3, 10, 11), so the dispatch's two spills are carried over the d phase's prologue here; the frame cells at the end are       's GCF (the zeroing re-uses nine of part 10's cells;       's g_joinA joins the two frames); gen_bitlen's two ways out meet at f + 0x1544; the state's address comes from its frame cell sa + 280 (the head spills it). The model steps are the ASan text's. The other comments are the ASan text's. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import
  SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux DSLayout FillWinMem TreeMem BitsModel BitsModel2 MemFill
  RomRead TreesRod BitsLib BuildTreeLib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import
  ZIface DeflateState Trees LmatchModel FillWinModel TreeModel SendModel TreesTab BuildTreeModel GenBitlenModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2F GenCodesModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowE1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowSym. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TreesApi6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TreesRod6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TreesRodA6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require TreesApiF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DKBase6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DeflKitA6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require RtCellsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import BtA_1.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require BtA_2. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require BtA_3. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require BtA_4. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require BtA_5. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require BtA_9. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require BtA_10. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require BtA_11. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require BtA_12. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require BtA_15. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require BtA_16. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require BtA_17. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require BtA_18. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require BtA_21. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require BtA_22. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require PqDownHeapB6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require PqDownHeapB6aW.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require BuildTree6u_1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require BuildTree6u_2. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require BuildTree6u_6. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require BuildTree6u_pq.
Import ListNotations.
Local Open Scope Z_scope.
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import BtA_23.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

Section Walk.
Variables (F : franges) (mem0 mem : word -> option byte).
Variables (S : Z) (p : ds_ptrs) (PBL : Z) (ds : deflate_state) (ra : word) (sp sa : Z).
Variable (t : tree_id).
Variable (RNG : footprint).
Local Abbreviation PB := (p_pending_buf p).
Local Abbreviation T := (S + toff t).
Local Abbreviation E := (sd_elems t).
Local Abbreviation U := (bt_upd ds t).
Local Abbreviation ML := (sd_max_length t).
Local Abbreviation BASE := (sd_extra_base t).

Hypothesis HH : BTHa F mem0 mem S p PBL ds ra sp sa RNG.

Let HFS : sub_franges F S dsl_SIZE := bta_FS _ _ _ _ _ _ _ _ _ _ _ HH.
Let Hcf : call_frame F mem S PB PBL sp TreesApiF6a.BT_FRAME6a := bta_fr _ _ _ _ _ _ _ _ _ _ _ HH.
Let HBR0 : BR6a F mem0 S p PBL mem ds := bta_br _ _ _ _ _ _ _ _ _ _ _ HH.
Let HRC0 : trees_rod_clearA mem := bta_rod _ _ _ _ _ _ _ _ _ _ _ HH.
Let HSZ0 : shz0 s6a_segs mem S dsl_SIZE := bta_shz _ _ _ _ _ _ _ _ _ _ _ HH.
Let HAS : amem_rng S dsl_SIZE := bta_amS _ _ _ _ _ _ _ _ _ _ _ HH.
Let HAF : amem_rng (sp - TreesApiF6a.BT_FRAME6a) TreesApiF6a.BT_FRAME6a := bta_amF _ _ _ _ _ _ _ _ _ _ _ HH.
Let Hsa : sa mod 32 = 0 /\ sp - 511 <= sa <= sp - 480 := bta_sa _ _ _ _ _ _ _ _ _ _ _ HH.
(* seat G, the both image: on both BTHa has these two fields (the ASan text takes them as a Section hypothesis and
   as a premise of the walk) *)
Let HHI : HIGHMEM_LO <= sp - TreesApiF6a.BT_FRAME6a := bta_hi _ _ _ _ _ _ _ _ _ _ _ HH.
Let HIMG : forall x, in_franges F x -> ~ (DKBase6a.IMG6A_LO <= x < DKBase6a.IMG6A_HI) := bta_img _ _ _ _ _ _ _ _ _ _ _ HH.
Let Htt : 212 <= toff t /\ toff t + 4 * tsize t <= 2904 /\ 1 <= tsize t <= 573 := toff_tsize t.

Local Abbreviation CI := (BtA_1.CI F mem0 S p PBL sp sa).
Local Abbreviation LOC := (BtA_1.LOC S sa t).
Local Abbreviation LOC2 := (BtA_2.LOC2 S sa t).
Local Abbreviation LOCG := (BtA_10.LOCG S sa t).
Local Abbreviation SHF FBa := (FBa / 2 ^ 3 + 2147450880).
Local Abbreviation FBF := (BtA_18.FBF F S p PBL sa RNG).
Local Abbreviation FBM := BtA_18.FBM.
Local Abbreviation CIN := (BtA_18.CIN F mem0 S p PBL sp).
Local Abbreviation GCB := (BtA_18.GCB S sa t).
Local Abbreviation GCF := (BtA_18.GCF S sa t).
Local Abbreviation X0 := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.BuildTree6u_1.X0 ds t).

(* the walk's writes, all of them: the state, pqdownheap's frame window and the spills, the frame and its shadow *)
Definition WW (FBa : Z) : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.franges := [(S, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.dsl_SIZE); (sa - 192, 568); (FBa, 96); (SHF FBa, 12)].
(* the registers the walk may change: all but sp, gp, tp and s0 *)
Definition CLOBW : list reg :=
  [1; 5; 6; 7; 9; 10; 11; 12; 13; 14; 15; 16; 17; 18; 19; 20; 21; 22; 23; 24; 25; 26; 27; 28; 29; 30; 31]%bv.

(* the shadow of a client range apart from the frame misses every range the walk writes *)
Lemma ww_disj : forall FBa X n, FBF FBa ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng X n -> 0 < n -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.BtA_1.apz X n FBa 96 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.disj_franges (WW FBa) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of X) (Z.of_nat (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.nshz X n)).
Proof using HHI Hsa HAF HAS HH sp ra ds mem mem0.
  intros FBa X n HFB0 HAX Hn HXF.
  pose proof HFB0 as (H32 & Himg & HAFB & _).
  pose proof HAS as HS'. pose proof HAF as HF'. pose proof Hsa as Hsa'. pose proof HHI as HHI'.
  unfold amem_rng, SHB, HIGHMEM_LO, TreesApiF6a.BT_FRAME6a, dsl_SIZE in *.
  assert (NE : Z.of_nat (nshz X n) = Z.shiftr (X + n - 1) 3 - Z.shiftr X 3 + 1).
  { unfold nshz. rewrite Z2Nat.id; [reflexivity|]. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
    Z.div_mod_to_equations. lia. }
  intros x Hx Hin. rewrite NE in Hx. unfold shadow_of, SHB in Hx. rewrite !Z.shiftr_div_pow2 in Hx by lia.
  change (2 ^ 3) with 8 in Hx.
  assert (B1 : 2147450880 <= x < 2147450880 + 2 ^ 44) by (Z.div_mod_to_equations; lia).
  unfold WW in Hin. cbn [in_franges] in Hin. unfold dsl_SIZE in Hin.
  destruct Hin as [Hi|[Hi|[Hi|[Hi|[]]]]]; try lia.
  unfold apz in HXF. change (2 ^ 3) with 8 in Hi. Z.div_mod_to_equations. lia.
Qed.

(* seat G, the both image: the shadow base's two cells (in the image) across the walk's writes: the state lies in F,
   apart from the image (bta_img); the frame window is in HighMem (bta_hi); the frame and its shadow lie above the
   image *)
Lemma w0_shb : forall FBa m1 m, AddrAU.img_hi <= FBa -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.agree_out (WW FBa) m1 m ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shbase_ok OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m1 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shbase_ok OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m.
Proof using HIMG HHI Hsa HFS HH RNG sp ra ds PBL p mem mem0 F.
  intros FBa m1 m Himg HAG [G V].
  pose proof HFS as HFS'. pose proof HIMG as HIMG'. pose proof HHI as HHI'. pose proof Hsa as Hsa'.
  unfold HIGHMEM_LO, TreesApiF6a.BT_FRAME6a in HHI'.
  assert (NI : forall x : word, DKBase6a.IMG6A_LO <= bv_unsigned x < DKBase6a.IMG6A_HI -> m x = m1 x).
  { intros x Hx. apply HAG. intros [H|[H|[H|[H|[]]]]]; cbn in H.
    - exact (HIMG' _ (HFS' _ H) Hx).
    - unfold DKBase6a.IMG6A_LO, DKBase6a.IMG6A_HI in Hx. lia.
    - unfold DKBase6a.IMG6A_LO, DKBase6a.IMG6A_HI in Hx. lia.
    - unfold DKBase6a.IMG6A_LO, DKBase6a.IMG6A_HI in Hx. try change (2 ^ 3) with 8 in H. Z.div_mod_to_equations. lia. }
  split; eapply DeflKitA6a.rw_cells_eq_on; [exact G | | exact V | ];
    intros x Hx; apply NI; cbn in Hx;
    unfold A_SHGOT, A_SHVAR, DKBase6a.IMG6A_LO, DKBase6a.IMG6A_HI in *; lia.
Qed.

(* a register fact through a block's frame, or dropped *)
Ltac carry Hfr R :=
  repeat match goal with
  | H : getr R ?r = _ |- _ => first [ rewrite <- (Hfr r) in H by reflexivity | clear H ]
  end.
Ltac rsplit :=
  repeat match goal with
  | H : getr _ _ = _ /\ _ |- _ => let H1 := fresh "G" in destruct H as [H1 H]
  | H : (getr _ _ = _ /\ _) /\ _ |- _ => let H1 := fresh "G" in destruct H as [H1 H]
  end.
Ltac runf H :=
  unfold BtA_1.L1REGS, BtA_1.P2REGS, BtA_3.DREGS, BtA_3.Q0REGS, BtA_4.QPRE, BtA_5.MREGS, BtA_10.G1REGS,
    BtA_10.G3REGS, BtA_12.GLR, BtA_12.GBASE, BtA_16.H1O, BtA_16.H1C, BtA_17.O3, BtA_17.OB in H.
Ltac rprove := repeat split; assumption.
Ltac fw Hfr := let r := fresh "r" in let Hr := fresh "Hr" in
  intros r Hr; apply Hfr; eapply reg_in_sub; [|exact Hr]; reflexivity.
Ltac incl := let x := fresh "x" in let Hx := fresh "Hx" in
  intros x Hx; unfold WW, BtA_1.WP2, BtA_1.GB, BtA_11.ZW, dsl_SIZE in Hx |- *;
  cbn [in_franges] in Hx |- *; clear - Hx; lia.

(* the static data's places (t's cases) *)
Lemma SDA_rngA : AddrAU.d_static_l_desc <= SDAa t /\ SDAa t + 32 <= (AddrAU.d_static_bl_desc + 0x20).
Proof using. clear - t. destruct t; cbn; unfold SDL_A, SDD_A, SDB_A; lia. Qed.
Lemma EXP_rngW : AddrAU.d_extra_lbits <= EXP R6a t /\ EXP R6a t + 4 * (E - BASE) <= (AddrAU.d_extra_blbits + 0x4c) /\ 19 <= E - BASE.
Proof using. clear - t. destruct t; cbn; unfold L_CODES, D_CODES, BL_CODES, LITERALS, LENGTH_CODES; lia. Qed.
Lemma slen_posA : 1 <= BtA_2.slenA t.
Proof using. clear - t. destruct t; cbn; lia. Qed.

  (** one stage of the proof below, stated over the facts it uses, so that the final proof term stays small *)
  Lemma bt_walkA_tl :
    forall (regs : bvmap 5 (bv 64)),
    forall (FBa Fv SPq : Z),
    forall (RFC0 : forall (i : Z) (_ : and (Z.le 0 i) (Z.lt i (tsize t))), and (Z.le 0 (@arr_get Z (tree_fc ds t) i)) (Z.lt (@arr_get Z (tree_fc ds t) i) 65536)),
    forall (ROL0 : and (Z.le 0 (ds_opt_len ds)) (Z.lt (ds_opt_len ds) (Z.pow 2 64))),
    forall (RSL0 : and (Z.le 0 (ds_static_len ds)) (Z.lt (ds_static_len ds) (Z.pow 2 64))),
    forall (DL1 HP1 : arr),
    forall (HL1 : Z),
    forall (DP1 : arr),
    forall (mc1 : Z),
    forall (FC2 HP2 : arr),
    forall (HL2 : Z),
    forall (DP2 : arr),
    forall (OL2 SL2 mc2 : Z),
    forall (Hheap3 : forall (i : Z) (_ : and (Z.le 1 i) (Z.le i HL2)), and (Z.le 0 (heap_get (bt_upd ds t FC2 DL1 HP2 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) i)) (Z.lt (heap_get (bt_upd ds t FC2 DL1 HP2 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) i) (tsize t))),
    forall (Hdepth3 : forall (i : Z) (_ : and (Z.le 0 i) (Z.lt i 573)), and (Z.le 0 (depth_get (bt_upd ds t FC2 DL1 HP2 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) i)) (Z.lt (depth_get (bt_upd ds t FC2 DL1 HP2 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) i) 256)),
    forall (Hfreq3 : forall (i : Z) (_ : and (Z.le 0 i) (Z.lt i (tsize t))), and (Z.le 0 (Freq (bt_upd ds t FC2 DL1 HP2 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) t i)) (Z.lt (Freq (bt_upd ds t FC2 DL1 HP2 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) t i) 65536)),
    forall (HS4 : and (forall (h : Z) (_ : and (Z.le (Z.add (ds_heap_max (heap_set (set_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div HL2 2)) (bt_upd ds t FC2 DL1 HP2 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) t (Z.div HL2 2)) t (sd_elems t)) (Z.sub (ds_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div HL2 2)) (bt_upd ds t FC2 DL1 HP2 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) t (Z.div HL2 2)) t (sd_elems t))) 1)) (ds_heap_max (set_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div HL2 2)) (bt_upd ds t FC2 DL1 HP2 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) t (Z.div HL2 2)) t (sd_elems t)) (Z.sub (ds_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div HL2 2)) (bt_upd ds t FC2 DL1 HP2 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) t (Z.div HL2 2)) t (sd_elems t))) 1))) (heap_get (set_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div HL2 2)) (bt_upd ds t FC2 DL1 HP2 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) t (Z.div HL2 2)) t (sd_elems t)) (Z.sub (ds_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div HL2 2)) (bt_upd ds t FC2 DL1 HP2 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) t (Z.div HL2 2)) t (sd_elems t))) 1)) SMALLEST))) 1) h) (Z.lt h HEAP_SIZE)), and (Z.le 0 (heap_get (heap_set (set_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div HL2 2)) (bt_upd ds t FC2 DL1 HP2 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) t (Z.div HL2 2)) t (sd_elems t)) (Z.sub (ds_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div HL2 2)) (bt_upd ds t FC2 DL1 HP2 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) t (Z.div HL2 2)) t (sd_elems t))) 1)) (ds_heap_max (set_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div HL2 2)) (bt_upd ds t FC2 DL1 HP2 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) t (Z.div HL2 2)) t (sd_elems t)) (Z.sub (ds_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div HL2 2)) (bt_upd ds t FC2 DL1 HP2 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) t (Z.div HL2 2)) t (sd_elems t))) 1))) (heap_get (set_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div HL2 2)) (bt_upd ds t FC2 DL1 HP2 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) t (Z.div HL2 2)) t (sd_elems t)) (Z.sub (ds_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div HL2 2)) (bt_upd ds t FC2 DL1 HP2 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) t (Z.div HL2 2)) t (sd_elems t))) 1)) SMALLEST)) h)) (Z.lt (heap_get (heap_set (set_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div HL2 2)) (bt_upd ds t FC2 DL1 HP2 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) t (Z.div HL2 2)) t (sd_elems t)) (Z.sub (ds_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div HL2 2)) (bt_upd ds t FC2 DL1 HP2 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) t (Z.div HL2 2)) t (sd_elems t))) 1)) (ds_heap_max (set_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div HL2 2)) (bt_upd ds t FC2 DL1 HP2 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) t (Z.div HL2 2)) t (sd_elems t)) (Z.sub (ds_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div HL2 2)) (bt_upd ds t FC2 DL1 HP2 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) t (Z.div HL2 2)) t (sd_elems t))) 1))) (heap_get (set_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div HL2 2)) (bt_upd ds t FC2 DL1 HP2 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) t (Z.div HL2 2)) t (sd_elems t)) (Z.sub (ds_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div HL2 2)) (bt_upd ds t FC2 DL1 HP2 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) t (Z.div HL2 2)) t (sd_elems t))) 1)) SMALLEST)) h) (tsize t))) (and (forall (i : Z) (_ : and (Z.le 0 i) (Z.lt i (tsize t))), and (Z.le 0 (@arr_get Z (tree_dl (heap_set (set_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div HL2 2)) (bt_upd ds t FC2 DL1 HP2 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) t (Z.div HL2 2)) t (sd_elems t)) (Z.sub (ds_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div HL2 2)) (bt_upd ds t FC2 DL1 HP2 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) t (Z.div HL2 2)) t (sd_elems t))) 1)) (ds_heap_max (set_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div HL2 2)) (bt_upd ds t FC2 DL1 HP2 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) t (Z.div HL2 2)) t (sd_elems t)) (Z.sub (ds_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div HL2 2)) (bt_upd ds t FC2 DL1 HP2 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) t (Z.div HL2 2)) t (sd_elems t))) 1))) (heap_get (set_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div HL2 2)) (bt_upd ds t FC2 DL1 HP2 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) t (Z.div HL2 2)) t (sd_elems t)) (Z.sub (ds_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div HL2 2)) (bt_upd ds t FC2 DL1 HP2 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) t (Z.div HL2 2)) t (sd_elems t))) 1)) SMALLEST)) t) i)) (Z.lt (@arr_get Z (tree_dl (heap_set (set_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div HL2 2)) (bt_upd ds t FC2 DL1 HP2 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) t (Z.div HL2 2)) t (sd_elems t)) (Z.sub (ds_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div HL2 2)) (bt_upd ds t FC2 DL1 HP2 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) t (Z.div HL2 2)) t (sd_elems t))) 1)) (ds_heap_max (set_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div HL2 2)) (bt_upd ds t FC2 DL1 HP2 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) t (Z.div HL2 2)) t (sd_elems t)) (Z.sub (ds_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div HL2 2)) (bt_upd ds t FC2 DL1 HP2 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) t (Z.div HL2 2)) t (sd_elems t))) 1))) (heap_get (set_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div HL2 2)) (bt_upd ds t FC2 DL1 HP2 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) t (Z.div HL2 2)) t (sd_elems t)) (Z.sub (ds_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div HL2 2)) (bt_upd ds t FC2 DL1 HP2 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) t (Z.div HL2 2)) t (sd_elems t))) 1)) SMALLEST)) t) i) 65536)) (and (gb1_ok t mc2 573 (set_Len (set_bl_count (heap_set (set_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div HL2 2)) (bt_upd ds t FC2 DL1 HP2 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) t (Z.div HL2 2)) t (sd_elems t)) (Z.sub (ds_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div HL2 2)) (bt_upd ds t FC2 DL1 HP2 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) t (Z.div HL2 2)) t (sd_elems t))) 1)) (ds_heap_max (set_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div HL2 2)) (bt_upd ds t FC2 DL1 HP2 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) t (Z.div HL2 2)) t (sd_elems t)) (Z.sub (ds_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div HL2 2)) (bt_upd ds t FC2 DL1 HP2 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) t (Z.div HL2 2)) t (sd_elems t))) 1))) (heap_get (set_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div HL2 2)) (bt_upd ds t FC2 DL1 HP2 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) t (Z.div HL2 2)) t (sd_elems t)) (Z.sub (ds_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div HL2 2)) (bt_upd ds t FC2 DL1 HP2 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) t (Z.div HL2 2)) t (sd_elems t))) 1)) SMALLEST)) (@arr_fill Z (ds_bl_count (heap_set (set_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div HL2 2)) (bt_upd ds t FC2 DL1 HP2 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) t (Z.div HL2 2)) t (sd_elems t)) (Z.sub (ds_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div HL2 2)) (bt_upd ds t FC2 DL1 HP2 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) t (Z.div HL2 2)) t (sd_elems t))) 1)) (ds_heap_max (set_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div HL2 2)) (bt_upd ds t FC2 DL1 HP2 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) t (Z.div HL2 2)) t (sd_elems t)) (Z.sub (ds_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div HL2 2)) (bt_upd ds t FC2 DL1 HP2 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) t (Z.div HL2 2)) t (sd_elems t))) 1))) (heap_get (set_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div HL2 2)) (bt_upd ds t FC2 DL1 HP2 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) t (Z.div HL2 2)) t (sd_elems t)) (Z.sub (ds_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div HL2 2)) (bt_upd ds t FC2 DL1 HP2 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) t (Z.div HL2 2)) t (sd_elems t))) 1)) SMALLEST))) 0 (Z.add MAX_BITS 1) 0)) t (heap_get (set_bl_count (heap_set (set_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div HL2 2)) (bt_upd ds t FC2 DL1 HP2 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) t (Z.div HL2 2)) t (sd_elems t)) (Z.sub (ds_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div HL2 2)) (bt_upd ds t FC2 DL1 HP2 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) t (Z.div HL2 2)) t (sd_elems t))) 1)) (ds_heap_max (set_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div HL2 2)) (bt_upd ds t FC2 DL1 HP2 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) t (Z.div HL2 2)) t (sd_elems t)) (Z.sub (ds_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div HL2 2)) (bt_upd ds t FC2 DL1 HP2 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) t (Z.div HL2 2)) t (sd_elems t))) 1))) (heap_get (set_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div HL2 2)) (bt_upd ds t FC2 DL1 HP2 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) t (Z.div HL2 2)) t (sd_elems t)) (Z.sub (ds_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div HL2 2)) (bt_upd ds t FC2 DL1 HP2 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) t (Z.div HL2 2)) t (sd_elems t))) 1)) SMALLEST)) (@arr_fill Z (ds_bl_count (heap_set (set_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div HL2 2)) (bt_upd ds t FC2 DL1 HP2 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) t (Z.div HL2 2)) t (sd_elems t)) (Z.sub (ds_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div HL2 2)) (bt_upd ds t FC2 DL1 HP2 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) t (Z.div HL2 2)) t (sd_elems t))) 1)) (ds_heap_max (set_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div HL2 2)) (bt_upd ds t FC2 DL1 HP2 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) t (Z.div HL2 2)) t (sd_elems t)) (Z.sub (ds_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div HL2 2)) (bt_upd ds t FC2 DL1 HP2 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) t (Z.div HL2 2)) t (sd_elems t))) 1))) (heap_get (set_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div HL2 2)) (bt_upd ds t FC2 DL1 HP2 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) t (Z.div HL2 2)) t (sd_elems t)) (Z.sub (ds_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div HL2 2)) (bt_upd ds t FC2 DL1 HP2 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) t (Z.div HL2 2)) t (sd_elems t))) 1)) SMALLEST))) 0 (Z.add MAX_BITS 1) 0)) (ds_heap_max (set_bl_count (heap_set (set_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div HL2 2)) (bt_upd ds t FC2 DL1 HP2 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) t (Z.div HL2 2)) t (sd_elems t)) (Z.sub (ds_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div HL2 2)) (bt_upd ds t FC2 DL1 HP2 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) t (Z.div HL2 2)) t (sd_elems t))) 1)) (ds_heap_max (set_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div HL2 2)) (bt_upd ds t FC2 DL1 HP2 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) t (Z.div HL2 2)) t (sd_elems t)) (Z.sub (ds_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div HL2 2)) (bt_upd ds t FC2 DL1 HP2 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) t (Z.div HL2 2)) t (sd_elems t))) 1))) (heap_get (set_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div HL2 2)) (bt_upd ds t FC2 DL1 HP2 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) t (Z.div HL2 2)) t (sd_elems t)) (Z.sub (ds_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div HL2 2)) (bt_upd ds t FC2 DL1 HP2 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) t (Z.div HL2 2)) t (sd_elems t))) 1)) SMALLEST)) (@arr_fill Z (ds_bl_count (heap_set (set_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div HL2 2)) (bt_upd ds t FC2 DL1 HP2 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) t (Z.div HL2 2)) t (sd_elems t)) (Z.sub (ds_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div HL2 2)) (bt_upd ds t FC2 DL1 HP2 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) t (Z.div HL2 2)) t (sd_elems t))) 1)) (ds_heap_max (set_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div HL2 2)) (bt_upd ds t FC2 DL1 HP2 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) t (Z.div HL2 2)) t (sd_elems t)) (Z.sub (ds_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div HL2 2)) (bt_upd ds t FC2 DL1 HP2 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) t (Z.div HL2 2)) t (sd_elems t))) 1))) (heap_get (set_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div HL2 2)) (bt_upd ds t FC2 DL1 HP2 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) t (Z.div HL2 2)) t (sd_elems t)) (Z.sub (ds_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div HL2 2)) (bt_upd ds t FC2 DL1 HP2 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) t (Z.div HL2 2)) t (sd_elems t))) 1)) SMALLEST))) 0 (Z.add MAX_BITS 1) 0)))) 0) (Z.add (ds_heap_max (set_Len (set_bl_count (heap_set (set_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div HL2 2)) (bt_upd ds t FC2 DL1 HP2 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) t (Z.div HL2 2)) t (sd_elems t)) (Z.sub (ds_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div HL2 2)) (bt_upd ds t FC2 DL1 HP2 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) t (Z.div HL2 2)) t (sd_elems t))) 1)) (ds_heap_max (set_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div HL2 2)) (bt_upd ds t FC2 DL1 HP2 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) t (Z.div HL2 2)) t (sd_elems t)) (Z.sub (ds_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div HL2 2)) (bt_upd ds t FC2 DL1 HP2 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) t (Z.div HL2 2)) t (sd_elems t))) 1))) (heap_get (set_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div HL2 2)) (bt_upd ds t FC2 DL1 HP2 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) t (Z.div HL2 2)) t (sd_elems t)) (Z.sub (ds_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div HL2 2)) (bt_upd ds t FC2 DL1 HP2 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) t (Z.div HL2 2)) t (sd_elems t))) 1)) SMALLEST)) (@arr_fill Z (ds_bl_count (heap_set (set_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div HL2 2)) (bt_upd ds t FC2 DL1 HP2 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) t (Z.div HL2 2)) t (sd_elems t)) (Z.sub (ds_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div HL2 2)) (bt_upd ds t FC2 DL1 HP2 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) t (Z.div HL2 2)) t (sd_elems t))) 1)) (ds_heap_max (set_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div HL2 2)) (bt_upd ds t FC2 DL1 HP2 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) t (Z.div HL2 2)) t (sd_elems t)) (Z.sub (ds_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div HL2 2)) (bt_upd ds t FC2 DL1 HP2 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) t (Z.div HL2 2)) t (sd_elems t))) 1))) (heap_get (set_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div HL2 2)) (bt_upd ds t FC2 DL1 HP2 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) t (Z.div HL2 2)) t (sd_elems t)) (Z.sub (ds_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div HL2 2)) (bt_upd ds t FC2 DL1 HP2 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) t (Z.div HL2 2)) t (sd_elems t))) 1)) SMALLEST))) 0 (Z.add MAX_BITS 1) 0)) t (heap_get (set_bl_count (heap_set (set_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div HL2 2)) (bt_upd ds t FC2 DL1 HP2 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) t (Z.div HL2 2)) t (sd_elems t)) (Z.sub (ds_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div HL2 2)) (bt_upd ds t FC2 DL1 HP2 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) t (Z.div HL2 2)) t (sd_elems t))) 1)) (ds_heap_max (set_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div HL2 2)) (bt_upd ds t FC2 DL1 HP2 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) t (Z.div HL2 2)) t (sd_elems t)) (Z.sub (ds_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div HL2 2)) (bt_upd ds t FC2 DL1 HP2 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) t (Z.div HL2 2)) t (sd_elems t))) 1))) (heap_get (set_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div HL2 2)) (bt_upd ds t FC2 DL1 HP2 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) t (Z.div HL2 2)) t (sd_elems t)) (Z.sub (ds_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div HL2 2)) (bt_upd ds t FC2 DL1 HP2 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) t (Z.div HL2 2)) t (sd_elems t))) 1)) SMALLEST)) (@arr_fill Z (ds_bl_count (heap_set (set_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div HL2 2)) (bt_upd ds t FC2 DL1 HP2 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) t (Z.div HL2 2)) t (sd_elems t)) (Z.sub (ds_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div HL2 2)) (bt_upd ds t FC2 DL1 HP2 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) t (Z.div HL2 2)) t (sd_elems t))) 1)) (ds_heap_max (set_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div HL2 2)) (bt_upd ds t FC2 DL1 HP2 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) t (Z.div HL2 2)) t (sd_elems t)) (Z.sub (ds_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div HL2 2)) (bt_upd ds t FC2 DL1 HP2 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) t (Z.div HL2 2)) t (sd_elems t))) 1))) (heap_get (set_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div HL2 2)) (bt_upd ds t FC2 DL1 HP2 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) t (Z.div HL2 2)) t (sd_elems t)) (Z.sub (ds_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div HL2 2)) (bt_upd ds t FC2 DL1 HP2 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) t (Z.div HL2 2)) t (sd_elems t))) 1)) SMALLEST))) 0 (Z.add MAX_BITS 1) 0)) (ds_heap_max (set_bl_count (heap_set (set_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div HL2 2)) (bt_upd ds t FC2 DL1 HP2 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) t (Z.div HL2 2)) t (sd_elems t)) (Z.sub (ds_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div HL2 2)) (bt_upd ds t FC2 DL1 HP2 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) t (Z.div HL2 2)) t (sd_elems t))) 1)) (ds_heap_max (set_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div HL2 2)) (bt_upd ds t FC2 DL1 HP2 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) t (Z.div HL2 2)) t (sd_elems t)) (Z.sub (ds_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div HL2 2)) (bt_upd ds t FC2 DL1 HP2 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) t (Z.div HL2 2)) t (sd_elems t))) 1))) (heap_get (set_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div HL2 2)) (bt_upd ds t FC2 DL1 HP2 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) t (Z.div HL2 2)) t (sd_elems t)) (Z.sub (ds_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div HL2 2)) (bt_upd ds t FC2 DL1 HP2 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) t (Z.div HL2 2)) t (sd_elems t))) 1)) SMALLEST)) (@arr_fill Z (ds_bl_count (heap_set (set_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div HL2 2)) (bt_upd ds t FC2 DL1 HP2 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) t (Z.div HL2 2)) t (sd_elems t)) (Z.sub (ds_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div HL2 2)) (bt_upd ds t FC2 DL1 HP2 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) t (Z.div HL2 2)) t (sd_elems t))) 1)) (ds_heap_max (set_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div HL2 2)) (bt_upd ds t FC2 DL1 HP2 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) t (Z.div HL2 2)) t (sd_elems t)) (Z.sub (ds_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div HL2 2)) (bt_upd ds t FC2 DL1 HP2 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) t (Z.div HL2 2)) t (sd_elems t))) 1))) (heap_get (set_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div HL2 2)) (bt_upd ds t FC2 DL1 HP2 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) t (Z.div HL2 2)) t (sd_elems t)) (Z.sub (ds_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div HL2 2)) (bt_upd ds t FC2 DL1 HP2 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) t (Z.div HL2 2)) t (sd_elems t))) 1)) SMALLEST))) 0 (Z.add MAX_BITS 1) 0)))) 0)) 1) 0) (and (let '@pair _ _ s10 ovf := gen_bitlen_loop1 573 (set_Len (set_bl_count (heap_set (set_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div HL2 2)) (bt_upd ds t FC2 DL1 HP2 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) t (Z.div HL2 2)) t (sd_elems t)) (Z.sub (ds_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div HL2 2)) (bt_upd ds t FC2 DL1 HP2 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) t (Z.div HL2 2)) t (sd_elems t))) 1)) (ds_heap_max (set_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div HL2 2)) (bt_upd ds t FC2 DL1 HP2 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) t (Z.div HL2 2)) t (sd_elems t)) (Z.sub (ds_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div HL2 2)) (bt_upd ds t FC2 DL1 HP2 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) t (Z.div HL2 2)) t (sd_elems t))) 1))) (heap_get (set_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div HL2 2)) (bt_upd ds t FC2 DL1 HP2 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) t (Z.div HL2 2)) t (sd_elems t)) (Z.sub (ds_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div HL2 2)) (bt_upd ds t FC2 DL1 HP2 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) t (Z.div HL2 2)) t (sd_elems t))) 1)) SMALLEST)) (@arr_fill Z (ds_bl_count (heap_set (set_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div HL2 2)) (bt_upd ds t FC2 DL1 HP2 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) t (Z.div HL2 2)) t (sd_elems t)) (Z.sub (ds_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div HL2 2)) (bt_upd ds t FC2 DL1 HP2 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) t (Z.div HL2 2)) t (sd_elems t))) 1)) (ds_heap_max (set_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div HL2 2)) (bt_upd ds t FC2 DL1 HP2 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) t (Z.div HL2 2)) t (sd_elems t)) (Z.sub (ds_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div HL2 2)) (bt_upd ds t FC2 DL1 HP2 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) t (Z.div HL2 2)) t (sd_elems t))) 1))) (heap_get (set_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div HL2 2)) (bt_upd ds t FC2 DL1 HP2 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) t (Z.div HL2 2)) t (sd_elems t)) (Z.sub (ds_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div HL2 2)) (bt_upd ds t FC2 DL1 HP2 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) t (Z.div HL2 2)) t (sd_elems t))) 1)) SMALLEST))) 0 (Z.add MAX_BITS 1) 0)) t (heap_get (set_bl_count (heap_set (set_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div HL2 2)) (bt_upd ds t FC2 DL1 HP2 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) t (Z.div HL2 2)) t (sd_elems t)) (Z.sub (ds_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div HL2 2)) (bt_upd ds t FC2 DL1 HP2 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) t (Z.div HL2 2)) t (sd_elems t))) 1)) (ds_heap_max (set_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div HL2 2)) (bt_upd ds t FC2 DL1 HP2 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) t (Z.div HL2 2)) t (sd_elems t)) (Z.sub (ds_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div HL2 2)) (bt_upd ds t FC2 DL1 HP2 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) t (Z.div HL2 2)) t (sd_elems t))) 1))) (heap_get (set_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div HL2 2)) (bt_upd ds t FC2 DL1 HP2 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) t (Z.div HL2 2)) t (sd_elems t)) (Z.sub (ds_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div HL2 2)) (bt_upd ds t FC2 DL1 HP2 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) t (Z.div HL2 2)) t (sd_elems t))) 1)) SMALLEST)) (@arr_fill Z (ds_bl_count (heap_set (set_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div HL2 2)) (bt_upd ds t FC2 DL1 HP2 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) t (Z.div HL2 2)) t (sd_elems t)) (Z.sub (ds_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div HL2 2)) (bt_upd ds t FC2 DL1 HP2 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) t (Z.div HL2 2)) t (sd_elems t))) 1)) (ds_heap_max (set_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div HL2 2)) (bt_upd ds t FC2 DL1 HP2 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) t (Z.div HL2 2)) t (sd_elems t)) (Z.sub (ds_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div HL2 2)) (bt_upd ds t FC2 DL1 HP2 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) t (Z.div HL2 2)) t (sd_elems t))) 1))) (heap_get (set_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div HL2 2)) (bt_upd ds t FC2 DL1 HP2 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) t (Z.div HL2 2)) t (sd_elems t)) (Z.sub (ds_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div HL2 2)) (bt_upd ds t FC2 DL1 HP2 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) t (Z.div HL2 2)) t (sd_elems t))) 1)) SMALLEST))) 0 (Z.add MAX_BITS 1) 0)) (ds_heap_max (set_bl_count (heap_set (set_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div HL2 2)) (bt_upd ds t FC2 DL1 HP2 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) t (Z.div HL2 2)) t (sd_elems t)) (Z.sub (ds_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div HL2 2)) (bt_upd ds t FC2 DL1 HP2 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) t (Z.div HL2 2)) t (sd_elems t))) 1)) (ds_heap_max (set_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div HL2 2)) (bt_upd ds t FC2 DL1 HP2 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) t (Z.div HL2 2)) t (sd_elems t)) (Z.sub (ds_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div HL2 2)) (bt_upd ds t FC2 DL1 HP2 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) t (Z.div HL2 2)) t (sd_elems t))) 1))) (heap_get (set_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div HL2 2)) (bt_upd ds t FC2 DL1 HP2 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) t (Z.div HL2 2)) t (sd_elems t)) (Z.sub (ds_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div HL2 2)) (bt_upd ds t FC2 DL1 HP2 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) t (Z.div HL2 2)) t (sd_elems t))) 1)) SMALLEST)) (@arr_fill Z (ds_bl_count (heap_set (set_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div HL2 2)) (bt_upd ds t FC2 DL1 HP2 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) t (Z.div HL2 2)) t (sd_elems t)) (Z.sub (ds_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div HL2 2)) (bt_upd ds t FC2 DL1 HP2 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) t (Z.div HL2 2)) t (sd_elems t))) 1)) (ds_heap_max (set_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div HL2 2)) (bt_upd ds t FC2 DL1 HP2 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) t (Z.div HL2 2)) t (sd_elems t)) (Z.sub (ds_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div HL2 2)) (bt_upd ds t FC2 DL1 HP2 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) t (Z.div HL2 2)) t (sd_elems t))) 1))) (heap_get (set_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div HL2 2)) (bt_upd ds t FC2 DL1 HP2 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) t (Z.div HL2 2)) t (sd_elems t)) (Z.sub (ds_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div HL2 2)) (bt_upd ds t FC2 DL1 HP2 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) t (Z.div HL2 2)) t (sd_elems t))) 1)) SMALLEST))) 0 (Z.add MAX_BITS 1) 0)))) 0) t mc2 (sd_extra_base t) (sd_max_length t) (Z.add (ds_heap_max (set_Len (set_bl_count (heap_set (set_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div HL2 2)) (bt_upd ds t FC2 DL1 HP2 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) t (Z.div HL2 2)) t (sd_elems t)) (Z.sub (ds_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div HL2 2)) (bt_upd ds t FC2 DL1 HP2 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) t (Z.div HL2 2)) t (sd_elems t))) 1)) (ds_heap_max (set_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div HL2 2)) (bt_upd ds t FC2 DL1 HP2 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) t (Z.div HL2 2)) t (sd_elems t)) (Z.sub (ds_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div HL2 2)) (bt_upd ds t FC2 DL1 HP2 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) t (Z.div HL2 2)) t (sd_elems t))) 1))) (heap_get (set_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div HL2 2)) (bt_upd ds t FC2 DL1 HP2 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) t (Z.div HL2 2)) t (sd_elems t)) (Z.sub (ds_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div HL2 2)) (bt_upd ds t FC2 DL1 HP2 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) t (Z.div HL2 2)) t (sd_elems t))) 1)) SMALLEST)) (@arr_fill Z (ds_bl_count (heap_set (set_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div HL2 2)) (bt_upd ds t FC2 DL1 HP2 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) t (Z.div HL2 2)) t (sd_elems t)) (Z.sub (ds_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div HL2 2)) (bt_upd ds t FC2 DL1 HP2 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) t (Z.div HL2 2)) t (sd_elems t))) 1)) (ds_heap_max (set_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div HL2 2)) (bt_upd ds t FC2 DL1 HP2 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) t (Z.div HL2 2)) t (sd_elems t)) (Z.sub (ds_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div HL2 2)) (bt_upd ds t FC2 DL1 HP2 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) t (Z.div HL2 2)) t (sd_elems t))) 1))) (heap_get (set_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div HL2 2)) (bt_upd ds t FC2 DL1 HP2 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) t (Z.div HL2 2)) t (sd_elems t)) (Z.sub (ds_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div HL2 2)) (bt_upd ds t FC2 DL1 HP2 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) t (Z.div HL2 2)) t (sd_elems t))) 1)) SMALLEST))) 0 (Z.add MAX_BITS 1) 0)) t (heap_get (set_bl_count (heap_set (set_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div HL2 2)) (bt_upd ds t FC2 DL1 HP2 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) t (Z.div HL2 2)) t (sd_elems t)) (Z.sub (ds_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div HL2 2)) (bt_upd ds t FC2 DL1 HP2 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) t (Z.div HL2 2)) t (sd_elems t))) 1)) (ds_heap_max (set_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div HL2 2)) (bt_upd ds t FC2 DL1 HP2 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) t (Z.div HL2 2)) t (sd_elems t)) (Z.sub (ds_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div HL2 2)) (bt_upd ds t FC2 DL1 HP2 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) t (Z.div HL2 2)) t (sd_elems t))) 1))) (heap_get (set_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div HL2 2)) (bt_upd ds t FC2 DL1 HP2 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) t (Z.div HL2 2)) t (sd_elems t)) (Z.sub (ds_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div HL2 2)) (bt_upd ds t FC2 DL1 HP2 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) t (Z.div HL2 2)) t (sd_elems t))) 1)) SMALLEST)) (@arr_fill Z (ds_bl_count (heap_set (set_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div HL2 2)) (bt_upd ds t FC2 DL1 HP2 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) t (Z.div HL2 2)) t (sd_elems t)) (Z.sub (ds_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div HL2 2)) (bt_upd ds t FC2 DL1 HP2 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) t (Z.div HL2 2)) t (sd_elems t))) 1)) (ds_heap_max (set_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div HL2 2)) (bt_upd ds t FC2 DL1 HP2 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) t (Z.div HL2 2)) t (sd_elems t)) (Z.sub (ds_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div HL2 2)) (bt_upd ds t FC2 DL1 HP2 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) t (Z.div HL2 2)) t (sd_elems t))) 1))) (heap_get (set_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div HL2 2)) (bt_upd ds t FC2 DL1 HP2 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) t (Z.div HL2 2)) t (sd_elems t)) (Z.sub (ds_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div HL2 2)) (bt_upd ds t FC2 DL1 HP2 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) t (Z.div HL2 2)) t (sd_elems t))) 1)) SMALLEST))) 0 (Z.add MAX_BITS 1) 0)) (ds_heap_max (set_bl_count (heap_set (set_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div HL2 2)) (bt_upd ds t FC2 DL1 HP2 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) t (Z.div HL2 2)) t (sd_elems t)) (Z.sub (ds_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div HL2 2)) (bt_upd ds t FC2 DL1 HP2 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) t (Z.div HL2 2)) t (sd_elems t))) 1)) (ds_heap_max (set_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div HL2 2)) (bt_upd ds t FC2 DL1 HP2 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) t (Z.div HL2 2)) t (sd_elems t)) (Z.sub (ds_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div HL2 2)) (bt_upd ds t FC2 DL1 HP2 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) t (Z.div HL2 2)) t (sd_elems t))) 1))) (heap_get (set_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div HL2 2)) (bt_upd ds t FC2 DL1 HP2 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) t (Z.div HL2 2)) t (sd_elems t)) (Z.sub (ds_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div HL2 2)) (bt_upd ds t FC2 DL1 HP2 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) t (Z.div HL2 2)) t (sd_elems t))) 1)) SMALLEST)) (@arr_fill Z (ds_bl_count (heap_set (set_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div HL2 2)) (bt_upd ds t FC2 DL1 HP2 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) t (Z.div HL2 2)) t (sd_elems t)) (Z.sub (ds_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div HL2 2)) (bt_upd ds t FC2 DL1 HP2 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) t (Z.div HL2 2)) t (sd_elems t))) 1)) (ds_heap_max (set_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div HL2 2)) (bt_upd ds t FC2 DL1 HP2 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) t (Z.div HL2 2)) t (sd_elems t)) (Z.sub (ds_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div HL2 2)) (bt_upd ds t FC2 DL1 HP2 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) t (Z.div HL2 2)) t (sd_elems t))) 1))) (heap_get (set_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div HL2 2)) (bt_upd ds t FC2 DL1 HP2 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) t (Z.div HL2 2)) t (sd_elems t)) (Z.sub (ds_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div HL2 2)) (bt_upd ds t FC2 DL1 HP2 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) t (Z.div HL2 2)) t (sd_elems t))) 1)) SMALLEST))) 0 (Z.add MAX_BITS 1) 0)))) 0)) 1) 0 in forall _ : not (@eq Z ovf 0), and (gb2_ok (sd_max_length t) 573 s10 ovf) (gb3_ok t mc2 (Z.to_nat (sd_max_length t)) (gen_bitlen_loop2 573 s10 (sd_max_length t) ovf) (sd_max_length t) HEAP_SIZE)) (forall (i : Z) (_ : and (Z.le 0 i) (Z.le i mc2)), and (Z.le 0 (Len (gen_bitlen (heap_set (set_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div HL2 2)) (bt_upd ds t FC2 DL1 HP2 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) t (Z.div HL2 2)) t (sd_elems t)) (Z.sub (ds_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div HL2 2)) (bt_upd ds t FC2 DL1 HP2 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) t (Z.div HL2 2)) t (sd_elems t))) 1)) (ds_heap_max (set_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div HL2 2)) (bt_upd ds t FC2 DL1 HP2 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) t (Z.div HL2 2)) t (sd_elems t)) (Z.sub (ds_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div HL2 2)) (bt_upd ds t FC2 DL1 HP2 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) t (Z.div HL2 2)) t (sd_elems t))) 1))) (heap_get (set_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div HL2 2)) (bt_upd ds t FC2 DL1 HP2 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) t (Z.div HL2 2)) t (sd_elems t)) (Z.sub (ds_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div HL2 2)) (bt_upd ds t FC2 DL1 HP2 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) t (Z.div HL2 2)) t (sd_elems t))) 1)) SMALLEST)) t) t i)) (Z.le (Len (gen_bitlen (heap_set (set_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div HL2 2)) (bt_upd ds t FC2 DL1 HP2 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) t (Z.div HL2 2)) t (sd_elems t)) (Z.sub (ds_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div HL2 2)) (bt_upd ds t FC2 DL1 HP2 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) t (Z.div HL2 2)) t (sd_elems t))) 1)) (ds_heap_max (set_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div HL2 2)) (bt_upd ds t FC2 DL1 HP2 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) t (Z.div HL2 2)) t (sd_elems t)) (Z.sub (ds_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div HL2 2)) (bt_upd ds t FC2 DL1 HP2 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) t (Z.div HL2 2)) t (sd_elems t))) 1))) (heap_get (set_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div HL2 2)) (bt_upd ds t FC2 DL1 HP2 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) t (Z.div HL2 2)) t (sd_elems t)) (Z.sub (ds_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div HL2 2)) (bt_upd ds t FC2 DL1 HP2 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2) t (Z.div HL2 2)) t (sd_elems t))) 1)) SMALLEST)) t) t i) 15)))))),
    forall (HSD : shz0 s6a_segs mem (SDAa t) 32),
    forall (HST : forall _ : not (@eq Z (STP R6a t) 0), shz0 s6a_segs mem (STP R6a t) (Z.mul 4 (BtA_2.slenA t))),
    forall (HEX : shz s6a_segs mem (EXP R6a t) (Z.mul 4 (Z.sub (sd_elems t) (sd_extra_base t)))),
    forall (HRT : RtCellsA.rt_cellsA mem),
    forall (HSPq : and (Z.le (Z.sub sa 96) SPq) (Z.le SPq sa)),
    forall (HFB0 : BtA_18.FBF F S p PBL sa RNG FBa),
    forall (HFM : BtA_18.FBM mem FBa),
    forall (HRI : rng RNG 65536 (Z.sub 6533120 65536)),
    forall (HRD : rng RNG (Z.add (Z.div AddrAU.d_static_l_desc (Z.pow 2 3)) 2147450880) 25),
    forall (HRT2 : rng RNG (Z.add (Z.div AddrAU.d__dist_code (Z.pow 2 3)) 2147450880) 425),
    forall (HC280 : cell s6a_segs mem (Z.add sa 280) 8 S),
    forall (R0 R1 R2 : bvmap 5 (bv 64)),
    forall (P9 : @eq (bv 64) (getr R2 9) (zw sa)),
    forall (P27 : @eq (bv 64) (getr R2 27) (zw 2147450880)),
    forall (P2 : @eq (bv 64) (getr R2 2) (zw SPq)),
    forall (HFv : and (Z.le 0 Fv) (Z.lt Fv (Z.pow 2 64))),
    forall (He : and (Z.le 19 (sd_elems t)) (Z.le (sd_elems t) 286)),
    forall (Hte : @eq Z (tsize t) (Z.add (Z.mul 2 (sd_elems t)) 1)),
    forall (Htt' : and (Z.le 212 (toff t)) (and (Z.le (Z.add (toff t) (Z.mul 4 (tsize t))) 2904) (and (Z.le 1 (tsize t)) (Z.le (tsize t) 573)))),
    forall (Hml : and (Z.le 7 (sd_max_length t)) (Z.le (sd_max_length t) 15)),
    forall (Hsa' : and (@eq Z (Z.modulo sa 32) 0) (and (Z.le (Z.sub sp 511) sa) (Z.le sa (Z.sub sp 480)))),
    forall (Hsp' : and (Z.le TreesApiF6a.BT_FRAME6a sp) (Z.le sp (Z.pow 2 63))),
    forall (HFf : sub_franges F (Z.sub sp TreesApiF6a.BT_FRAME6a) TreesApiF6a.BT_FRAME6a),
    forall (MF0 : mapped mem (Z.sub sp TreesApiF6a.BT_FRAME6a) TreesApiF6a.BT_FRAME6a),
    forall (HfS : or (Z.le (Z.add S dsl_SIZE) (Z.sub sp TreesApiF6a.BT_FRAME6a)) (Z.le sp S)),
    forall (HfP : or (Z.le (Z.add (p_pending_buf p) PBL) (Z.sub sp TreesApiF6a.BT_FRAME6a)) (Z.le sp (p_pending_buf p))),
    forall (HTL : tree_lens ds),
    forall (LFC0 : @eq Z (@arr_len Z (tree_fc ds t)) (tsize t)),
    forall (LDL0 : @eq Z (@arr_len Z (tree_dl ds t)) (tsize t)),
    forall (LBC0 : @eq Z (@arr_len Z (ds_bl_count ds)) 16),
    forall (LHP0 : @eq Z (@arr_len Z (ds_heap ds)) 573),
    forall (LDP0 : @eq Z (@arr_len Z (ds_depth ds)) 573),
    forall (H32 : @eq Z (Z.modulo FBa 32) 0),
    forall (Himg : Z.le AddrAU.img_hi FBa),
    forall (HAFB : amem_rng FBa 96),
    forall (Ap1 : apz S 5968 FBa 96),
    forall (Ap2 : apz (p_pending_buf p) PBL FBa 96),
    forall (Ap3 : apz FBa 96 sa 376),
    forall (Ap4 : apz S 5968 (Z.add (Z.div FBa (Z.pow 2 3)) 2147450880) 12),
    forall (Ap5 : apz (p_pending_buf p) PBL (Z.add (Z.div FBa (Z.pow 2 3)) 2147450880) 12),
    forall (HFB : sub_franges F FBa 96),
    forall (HFBs : sub_franges F (Z.add (Z.div FBa (Z.pow 2 3)) 2147450880) 12),
    forall (RFB : rng RNG FBa 96),
    forall (RFBs : rng RNG (Z.add (Z.div FBa (Z.pow 2 3)) 2147450880) 12),
    forall (MFB : mapped mem FBa 96),
    forall (MFS : mapped mem (Z.add (Z.div FBa (Z.pow 2 3)) 2147450880) 12),
    forall (HSB : shbase_ok s6a_segs mem),
    forall (HFBa : and (Z.le 0 FBa) (Z.lt FBa (Z.pow 2 63))),
    forall (RSD : and (Z.le AddrAU.d_static_l_desc (SDAa t)) (Z.le (Z.add (SDAa t) 32) (Z.add AddrAU.d_static_bl_desc 32))),
    forall (REX : and (Z.le AddrAU.d_extra_lbits (EXP R6a t)) (and (Z.le (Z.add (EXP R6a t) (Z.mul 4 (Z.sub (sd_elems t) (sd_extra_base t)))) (Z.add AddrAU.d_extra_blbits 76)) (Z.le 19 (Z.sub (sd_elems t) (sd_extra_base t))))),
    forall (RSL1 : Z.le 1 (BtA_2.slenA t)),
    forall (DSD : disj_franges (WW FBa) (shadow_of (SDAa t)) (Z.of_nat (nshz (SDAa t) 32))),
    forall (DST : forall _ : not (@eq Z (STP R6a t) 0), disj_franges (WW FBa) (shadow_of (STP R6a t)) (Z.of_nat (nshz (STP R6a t) (Z.mul 4 (BtA_2.slenA t))))),
    forall (DEX : disj_franges (WW FBa) (shadow_of (EXP R6a t)) (Z.of_nat (nshz (EXP R6a t) (Z.mul 4 (Z.sub (sd_elems t) (sd_extra_base t)))))),
    forall (DSS : disj_franges (WW FBa) (shadow_of S) (Z.of_nat (nshz S dsl_SIZE))),
    forall (E0 : @eq deflate_state (set_heap_max (set_heap_len ds 0) HEAP_SIZE) (BuildTree6u_1.X0 ds t)),
    forall (m1 : forall _ : bv 64, option (bv 8)),
    forall (Hms0 : mstepsF s6a_segs RNG (@mkst fx regs (waddr! (AddrAU.f_build_tree + 0xa8)) mem s6a_rom) (@mkst fx R0 (waddr! (AddrAU.f_build_tree + 0x2b8)) m1 s6a_rom)),
    forall (HC0 : BtA_1.CI F mem0 S p PBL sp sa m1 m1 (BuildTree6u_1.X0 ds t)),
    forall (G16 : @eq (bv 64) (getr R2 27) (zw 2147450880)),
    forall (G17 : @eq (bv 64) (getr R2 9) (zw sa)),
    forall (HR0 : @eq (bv 64) (getr R2 1) (zw (Z.add S (toff t)))),
    forall (HLOC : BtA_1.LOC S sa t m1 Fv FBa),
    forall (G : @eq (bv 64) (getr R2 20) (zw (Z.add S 2047))),
    forall (G0 : @eq (bv 64) (getr R2 25) (zw 4)),
    forall (G1 : @eq (bv 64) (getr R2 13) (zw (STP R6a t))),
    forall (HAG0 : agree_out (WP2 S sa FBa) mem m1),
    forall (Hfr0 : forall (r : bv 5) (_ : @eq bool (reg_in r CLOBP2) false), @eq (bv 64) (getr R0 r) (getr regs r)),
    forall (W01 : agree_out (WW FBa) mem m1),
    forall (HZ1 : shz0 s6a_segs m1 S dsl_SIZE),
    forall (HZT1 : forall _ : not (@eq Z (STP R6a t) 0), shz0 s6a_segs m1 (STP R6a t) (Z.mul 4 (BtA_2.slenA t))),
    forall (m2 : forall _ : bv 64, option (bv 8)),
    forall (E1 : @eq (prod deflate_state Z) (build_tree_loop1 (Z.to_nat (sd_elems t)) (bt_upd ds t (tree_fc ds t) (tree_dl ds t) (ds_heap ds) 0 573 (ds_depth ds) (ds_bl_count ds) (ds_opt_len ds) (ds_static_len ds) (max_code ds t)) t (sd_elems t) 0 (-1)) (@pair deflate_state Z (bt_upd ds t (tree_fc ds t) DL1 HP1 HL1 573 DP1 (ds_bl_count ds) (ds_opt_len ds) (ds_static_len ds) (max_code ds t)) mc1)),
    forall (Hms1 : mstepsF s6a_segs RNG (@mkst fx R0 (waddr! (AddrAU.f_build_tree + 0x2b8)) m1 s6a_rom) (@mkst fx R1 (waddr! (AddrAU.f_build_tree + 0x3e0)) m2 s6a_rom)),
    forall (HC1 : BtA_1.CI F mem0 S p PBL sp sa m1 m2 (bt_upd ds t (tree_fc ds t) DL1 HP1 HL1 573 DP1 (ds_bl_count ds) (ds_opt_len ds) (ds_static_len ds) (max_code ds t))),
    forall (G26 : @eq (bv 64) (getr R2 27) (zw 2147450880)),
    forall (G27 : @eq (bv 64) (getr R2 9) (zw sa)),
    forall (HR1 : @eq (bv 64) (getr R2 1) (zw (Z.add S (toff t)))),
    forall (Hhl1 : and (Z.le 0 HL1) (Z.le HL1 (sd_elems t))),
    forall (LDL1 : @eq Z (@arr_len Z DL1) (tsize t)),
    forall (LHP1 : @eq Z (@arr_len Z HP1) 573),
    forall (LDP1 : @eq Z (@arr_len Z DP1) 573),
    forall (Hinv1 : or (and (@eq Z mc1 (-1)) (@eq Z HL1 0)) (and (and (Z.le 0 mc1) (Z.lt mc1 (sd_elems t))) (Z.le 1 HL1))),
    forall (Hfr1 : forall (r : bv 5) (_ : @eq bool (reg_in r CLOB1) false), @eq (bv 64) (getr R1 r) (getr R0 r)),
    forall (mb m3 : forall _ : bv 64, option (bv 8)),
    forall (E2 : @eq (prod deflate_state Z) (build_tree_loop2 2 (bt_upd ds t (tree_fc ds t) DL1 HP1 HL1 573 DP1 (ds_bl_count ds) (ds_opt_len ds) (ds_static_len ds) (max_code ds t)) t mc1) (@pair deflate_state Z (bt_upd ds t FC2 DL1 HP2 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 (max_code ds t)) mc2)),
    forall (Hms2 : mstepsF s6a_segs RNG (@mkst fx R1 (waddr! (AddrAU.f_build_tree + 0x3e0)) m2 s6a_rom) (@mkst fx R2 (waddr! (AddrAU.f_build_tree + 0x614)) m3 s6a_rom)),
    forall (HC2 : BtA_1.CI F mem0 S p PBL sp sa mb m3 (bt_upd ds t FC2 DL1 HP2 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 (max_code ds t))),
    forall (HZb : shz0 s6a_segs mb S dsl_SIZE),
    forall (HLOCb : BtA_1.LOC S sa t mb Fv FBa),
    forall (HLOC2b : BtA_2.LOC2 S sa t mb),
    forall (HZTb : forall _ : not (@eq Z (STP R6a t) 0), shz0 s6a_segs mb (STP R6a t) (Z.mul 4 (BtA_2.slenA t))),
    forall (HAGb : agree_out (@cons (prod Z Z) (@pair Z Z S dsl_SIZE) (@cons (prod Z Z) (@pair Z Z sa 376) (@nil (prod Z Z)))) m2 mb),
    forall (G2 : @eq (bv 64) (getr R2 11) (zw HL2)),
    forall (G3 : @eq (bv 64) (getr R2 23) (zw mc2)),
    forall (G4 : @eq (bv 64) (getr R2 20) (zw (Z.add S 2047))),
    forall (G5 : @eq (bv 64) (getr R2 27) (zw 2147450880)),
    forall (G6 : @eq (bv 64) (getr R2 9) (zw sa)),
    forall (HD2 : @eq (bv 64) (getr R2 1) (zw (Z.add S (toff t)))),
    forall (Hhl2 : and (Z.le 2 HL2) (Z.le HL2 (sd_elems t))),
    forall (Hmc2 : and (Z.le 0 mc2) (Z.lt mc2 (sd_elems t))),
    forall (LFC2 : @eq Z (@arr_len Z FC2) (tsize t)),
    forall (LHP2 : @eq Z (@arr_len Z HP2) 573),
    forall (LDP2 : @eq Z (@arr_len Z DP2) 573),
    forall (ROL2 : and (Z.le 0 OL2) (Z.lt OL2 (Z.pow 2 64))),
    forall (RSL2 : and (Z.le 0 SL2) (Z.lt SL2 (Z.pow 2 64))),
    forall (Hfr2 : forall (r : bv 5) (_ : @eq bool (reg_in r BtA_22.CLOBPK) false), @eq (bv 64) (getr R2 r) (getr R1 r)),
    forall (PQ2 : BuildTree6u_pq.PQ t HL2 HP2),
    forall (RDP2 : forall (i : Z) (_ : and (Z.le 0 i) (Z.lt i 573)), and (Z.le 0 (@arr_get Z DP2 i)) (Z.lt (@arr_get Z DP2 i) 256)),
    forall (RFC2 : forall (i : Z) (_ : and (Z.le 0 i) (Z.lt i (tsize t))), and (Z.le 0 (@arr_get Z FC2 i)) (Z.lt (@arr_get Z FC2 i) 65536)),
    forall (W0b : agree_out (WW FBa) mem mb),
    @ex (bvmap 5 (bv 64)) (fun R : bvmap 5 (bv 64) => @ex (forall _ : bv 64, option (bv 8)) (fun m' : forall _ : bv 64, option (bv 8) => @ex Z (fun mc : Z => and (mstepsF s6a_segs RNG (@mkst fx regs (waddr! (AddrAU.f_build_tree + 0xa8)) mem s6a_rom) (@mkst fx R (waddr! (AddrAU.f_build_tree + 0x1830)) m' s6a_rom)) (and (BtA_18.CIN F mem0 S p PBL sp FBa m' m' (build_tree ds t)) (and (BtA_18.GCF S sa t m' Fv FBa mc) (and (BtA_18.FBM m' FBa) (and (BtA_18.GCB S sa t R FBa mc) (and (agree_out (WW FBa) mem m') (forall (r : bv 5) (_ : @eq bool (reg_in r CLOBW) false), @eq (bv 64) (getr R r) (getr regs r)))))))))).
  Proof using HAF HAS HBR0 HFS HHI HIMG HRC0 HSZ0 Hcf Hsa.
    intros regs FBa Fv SPq RFC0 ROL0 RSL0 DL1 HP1 HL1 DP1 mc1 FC2 HP2 HL2 DP2 OL2 SL2 mc2 Hheap3 Hdepth3 Hfreq3 HS4 HSD HST HEX HRT HSPq HFB0 HFM HRI HRD HRT2 HC280 R0 R1 R2 P9 P27 P2 HFv He Hte Htt' Hml Hsa' Hsp' HFf MF0 HfS HfP HTL LFC0 LDL0 LBC0 LHP0 LDP0 H32 Himg HAFB Ap1 Ap2 Ap3 Ap4 Ap5 HFB HFBs RFB RFBs MFB MFS HSB HFBa RSD REX RSL1 DSD DST DEX DSS E0 m1 Hms0 HC0 G16 G17 HR0 HLOC G G0 G1 HAG0 Hfr0 W01 HZ1 HZT1 m2 E1 Hms1 HC1 G26 G27 HR1 Hhl1 LDL1 LHP1 LDP1 Hinv1 Hfr1 mb m3 E2 Hms2 HC2 HZb HLOCb HLOC2b HZTb HAGb G2 G3 G4 G5 G6 HD2 Hhl2 Hmc2 LFC2 LHP2 LDP2 ROL2 RSL2 Hfr2 PQ2 RDP2 RFC2 W0b.
  (* ---- f + 0x614 .. f + 0x658: the d phase's prologue (it re-bases to m4) ---- *)
  destruct (BtA_3.d_proA F mem0 mem S p PBL ds ra sp sa t RNG HH R2 mb m3 FC2 DL1 HP2 HL2 573 DP2 (ds_bl_count ds) OL2 SL2
              (max_code ds t) mc2 Fv FBa HC2 HZb HLOCb ltac:(lia) ltac:(lia) HFBa ltac:(unfold BtA_3.DREGS; rprove))
    as (R3 & m4 & Hms3 & HC3 & HZ4 & HLOC4 & HL34 & HQ3 & HAG3 & Hfr3).
  assert (W04 : agree_out (WW FBa) mem m4).
  { eapply ag_step; [eapply ag_step; [exact W0b | exact (proj1 (proj2 (proj2 HC2))) | incl] | exact HAG3 | incl]. }
  (* seat G, the both image: the dispatch's two spills (sa + 304, sa + 288) on the d phase's base memory: the stretch
     mb .. m4 writes the state, pqdownheap's frame window and the d phase's three spills only *)
  assert (HLOC2_4 : LOC2 m4).
  { assert (AGb4 : agree_out [(S, dsl_SIZE); (sa - 192, 192); (sa + 160, 48)] mb m4).
    { eapply ag_step; [eapply ag_step; [apply agree_out_refl | exact (proj1 (proj2 (proj2 HC2))) | incl] | exact HAG3 | incl]. }
    destruct HLOC2b as (C1 & C2).
    unfold TreesApiF6a.BT_FRAME6a, dsl_SIZE in Hsp', HfS.
    split.
    - apply (cell_agree_out s6a_segs _ mb m4 (sa + 304) 8 _ AGb4); [| lia | cbn; lia | exact C1].
      intros x Hx [H|[H|[H|[]]]]; cbn in H; unfold dsl_SIZE in *; lia.
    - apply (cell_agree_out s6a_segs _ mb m4 (sa + 288) 8 _ AGb4); [| lia | cbn; lia | exact C2].
      intros x Hx [H|[H|[H|[]]]]; cbn in H; unfold dsl_SIZE in *; lia. }
  (* seat G, the both image: the shadow base's cells on the base memory of each stretch that calls pqdownheap *)
  assert (HSB4 : shbase_ok s6a_segs m4) by exact (w0_shb FBa mem m4 Himg W04 HSB).
  carry Hfr3 R2. runf HQ3. rsplit.
  (* ---- f + 0x658 .. f + 0x678: the heap's set-up (pqdownheap n = heap_len/2 .. 1, CALLED) ---- *)
  assert (Hdiv : 1 <= HL2 / 2 /\ HL2 / 2 * 2 <= HL2)
    by (pose proof (Z.div_mod HL2 2 ltac:(lia)); pose proof (Z.mod_pos_bound HL2 2 ltac:(lia)); lia).
  destruct (BtA_4.d_loopA F mem0 mem S p PBL ds ra sp sa t RNG HH PqDownHeapB6aW.pqdownheap_run6aB_ok
              FC2 DL1 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 mc2
              RFC2 RDP2 ltac:(lia) LFC2 LDP2 SPq HSPq (Z.to_nat (HL2 / 2)) (HL2 / 2) R3 m4 m4 HP2 ltac:(lia) HC3 HZ4 HSB4
              HLOC2_4 PQ2 LHP2 ltac:(unfold BtA_4.QPRE; rprove) ltac:(lia) ltac:(lia))
    as (R4 & m5 & HP4 & E4 & Hms4 & HC4 & PQ4 & LHP4 & HQ4 & Hfr4).
  unfold BtA_4.L3A in E4. rewrite E4 in HS4.
  carry Hfr4 R3. runf HQ4. rsplit.
  (* ---- f + 0x678 .. f + 0x708: the main loop's prologue (it re-bases to m6) ---- *)
  destruct (BtA_10.m_proA F mem0 mem S p PBL ds ra sp sa t RNG HH SPq R4 m4 m5 FC2 DL1 HP4 HL2 573 DP2 (ds_bl_count ds)
              OL2 SL2 mc2 Fv FBa mc2 HC4 HZ4 HLOC4 HLOC2_4 HL34 ltac:(lia) ltac:(lia)
              ltac:(unfold BtA_4.QPRE; rprove)
              ltac:(assumption) ltac:(assumption) ltac:(assumption) ltac:(assumption) ltac:(assumption))
    as (R5 & m6 & Hms5 & HC5 & HZ6 & HLOC6 & HLOC2_6 & HL36 & HLM6 & HLP6 & HM5 & HAG5 & Hfr5).
  assert (W06 : agree_out (WW FBa) mem m6).
  { eapply ag_step; [eapply ag_step; [exact W04 | exact (proj1 (proj2 (proj2 HC4))) | incl] | exact HAG5 | incl]. }
  assert (HSB6 : shbase_ok s6a_segs m6) by exact (w0_shb FBa mem m6 Himg W06 HSB).
  carry Hfr5 R4. runf HM5. rsplit.
  (* ---- f + 0x708 .. f + 0xb64: the main loop (both pqdownheap of an iteration CALLED) ---- *)
  destruct (BtA_9.e_loopA F mem0 mem S p PBL ds ra sp sa t RNG HH PqDownHeapB6aW.pqdownheap_run6aB_ok SPq HSPq
              (ds_bl_count ds) OL2 SL2 mc2 573%nat R5 m6 m6
              FC2 DL1 HP4 HL2 573 DP2 E Fv FBa HC5 HZ6 HSB6 HLOC6 HLOC2_6 HLM6 PQ4 LHP4
              (conj RFC2 (conj RDP2 (conj LFC2 LDP2))) LDL1
              ltac:(unfold BtA_5.MREGS; rprove) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia))
    as (R6 & m7 & FC5 & DL5 & HP5 & K & DP5 & E5 & Hms6 & HC6 & PQ6 & LHP6 & HRN6 & LDL6 & HR6 & H10_6 & EK & Hfr6).
  rewrite E5 in HS4.
  rewrite !(bt_heap_max ds t), !(bt_set_heap_max ds t), !(bt_heap_max ds t) in HS4. unfold SMALLEST in HS4.
  rewrite !(bt_heap_get ds t), !(bt_heap_set ds t) in HS4.
  pose proof HRN6 as (RFC6 & RDP6 & LFC6 & LDP6).
  assert (Rh1 : 0 <= arr_get HP5 1 < tsize t) by (apply PQ6; lia).
  rewrite !(bt_heap_max ds t) in HS4.
  destruct HS4 as (PQH & RDL5 & HSg).
  rewrite !(bt_tree_dl ds t) in RDL5.
  rewrite !(bt_bl_count ds t), !(bt_set_bl_count ds t) in HSg. change (MAX_BITS + 1) with 16 in HSg.
  rewrite !(bt_heap_max ds t), !(bt_heap_get ds t) in HSg.
  rewrite (arr_get_set HP5 (K - 1) (K - 1)) in HSg. unfold arr_inb in HSg. rewrite LHP6 in HSg.
  replace ((K - 1 =? K - 1) && ((0 <=? K - 1) && (K - 1 <? 573))) with true in HSg
    by (symmetry; rewrite !Bool.andb_true_iff, Z.eqb_eq, Z.leb_le, Z.ltb_lt; lia).
  rewrite !(bt_set_Len ds t) in HSg. rewrite !(bt_heap_max ds t) in HSg. replace (K - 1 + 1) with K in HSg by lia.
  destruct HSg as (HOK1 & HS10).
  assert (HK' : 2 <= K <= 571) by lia. assert (HK'' : 1 <= K <= 573) by lia.
  assert (PQH' : forall h, K <= h < 573 -> 0 <= arr_get (arr_set HP5 (K - 1) (arr_get HP5 1)) h < tsize t).
  { intros h Hh. pose proof (PQH h ltac:(unfold HEAP_SIZE, L_CODES, LITERALS, LENGTH_CODES; lia)) as X.
    rewrite bt_heap_get in X. exact X. }
  set (HP' := arr_set HP5 (K - 1) (arr_get HP5 1)) in *.
  carry Hfr6 R5. runf HR6. rsplit.
  (* ---- f + 0xb64 .. f + 0xbd4: heap[          ] = heap[1] ---- *)
  destruct (BtA_10.g1A F mem0 mem S p PBL ds ra sp sa t RNG HH SPq R6 m6 m7 FC5 DL5 HP5 K DP5 (ds_bl_count ds) OL2 SL2 mc2
              Fv FBa (E + HL2 - 1) HC6 HZ6 HLOC6 HLM6 LHP6 ltac:(lia) ltac:(lia) ltac:(lia)
              ltac:(unfold BtA_5.MREGS; rprove) ltac:(assumption))
    as (R7 & m8 & Hms7 & HC7 & HG7 & Hfr7).
  fold HP' in HC7.
  assert (W08 : agree_out (WW FBa) mem m8).
  { eapply ag_step; [exact W06 | exact (proj1 (proj2 (proj2 HC7))) | incl]. }
  carry Hfr7 R6. runf HG7. rsplit.
  (* ---- f + 0xbd4 .. f + 0xcb0: gen_bitlen's prologue (it re-bases to m9) ---- *)
  assert (HSD8 : shz0 s6a_segs m8 (SDAa t) 32)
    by exact (shz0_agree s6a_segs (WW FBa) mem m8 (SDAa t) 32 W08 DSD HSD).
  destruct (BtA_10.g3A F mem0 mem S p PBL ds ra sp sa t RNG HH SPq R7 m6 m8 FC5 DL5 HP' 1
              (K - 1) DP5 (ds_bl_count ds) OL2 SL2 mc2 Fv FBa HC7 HZ6 HLOC6 HLOC2_6 HL36 HLM6 HLP6 HSD8 ltac:(lia) HRD
              ltac:(unfold BtA_10.G1REGS; rprove))
    as (R8 & m9 & Hms8 & HC8 & HZ9 & HLG9 & HG8 & HAG8 & Hfr8).
  assert (W09 : agree_out (WW FBa) mem m9) by (eapply ag_step; [exact W08 | exact HAG8 | incl]).
  carry Hfr8 R7. runf HG8. rsplit.
  (* ---- f + 0xcb0 .. f + 0xf40: bl_count zeroed inline (      's part 11: it re-bases to m10 and re-uses nine of
     the frame's cells; g_joinA gives the frame behind it) ---- *)
  destruct (BtA_11.gz_zeroA F mem0 mem S p PBL ds ra sp sa t RNG HH R8 m9 m9 FC5 DL5 HP' 1 (K - 1) DP5 (ds_bl_count ds)
              OL2 SL2 mc2 HC8 HZ9 ltac:(assumption) ltac:(assumption) ltac:(assumption))
    as (R9 & m10 & Hms9 & HC9 & HZ10 & HLZ10 & X31z & HAG9 & Hfr9).
  assert (WW10 : agree_out (WW FBa) mem m10) by (eapply ag_step; [exact W09 | exact HAG9 | incl]).
  pose proof (BtA_12.g_joinA F mem0 mem S p PBL ds ra sp sa t RNG HH m9 m10 Fv FBa mc2 HLG9 HAG9 HLZ10) as HLH10.
  pose proof HLH10 as (HGF10 & _).
  assert (HGC10 : GCF m10 Fv FBa mc2).
  { destruct HLH10 as (_ & C176 & C184 & C240 & C256 & C272 & _ & _ & C280 & C304 & C160 & C168 & _ & HZc).
    unfold BtA_18.GCF. repeat (split; [assumption|]). exact HZc. }
  carry Hfr9 R8.
  set (BC' := arr_fill (ds_bl_count ds) 0 16 0) in *.
  (* ---- f + 0xf40 .. f + 0x1034: tree[heap[heap_max]].Len = 0, gen_bitlen's loop set-up ---- *)
  assert (LHP' : arr_len HP' = 573) by (subst HP'; rewrite arr_len_set; exact LHP6).
  assert (Eh1 : arr_get HP' (K - 1) = arr_get HP5 1).
  { subst HP'. rewrite arr_get_set. unfold arr_inb. rewrite LHP6.
    replace ((K - 1 =? K - 1) && ((0 <=? K - 1) && (K - 1 <? 573))) with true
      by (symmetry; rewrite !Bool.andb_true_iff, Z.eqb_eq, Z.leb_le, Z.ltb_lt; lia). reflexivity. }
  destruct (BtA_12.hA F mem0 mem S p PBL ds ra sp sa t RNG HH R9 m10 m10 FC5 DL5 HP' 1 (K - 1) DP5 BC' OL2 SL2 mc2
              HC9 HZ10 HGF10 LHP' ltac:(lia) ltac:(rewrite Eh1; exact Rh1)
              ltac:(assumption) ltac:(assumption) ltac:(assumption) ltac:(assumption) ltac:(assumption)
              ltac:(assumption) ltac:(assumption) ltac:(assumption) ltac:(assumption) ltac:(assumption))
    as (R10 & m11 & Hms10 & HC10 & HGL10 & Hfr10).
  rewrite Eh1 in HC10. replace (K - 1 + 1) with K in HGL10 by lia.
  set (DL' := arr_set DL5 (arr_get HP5 1) (wrap16 0)) in *.
  assert (GI0 : CI m10 m11 (U FC5 DL' HP' 1 (K - 1) DP5 BC' OL2 SL2 mc2)
                /\ (forall i, 0 <= i < tsize t -> 0 <= arr_get DL' i < 65536) /\ arr_len DL' = tsize t
                /\ (forall i, 0 <= i < 16 -> 0 <= arr_get BC' i < 65536) /\ arr_len BC' = 16
                /\ 0 <= OL2 < 2 ^ 64 /\ 0 <= SL2 < 2 ^ 64).
  { split; [exact HC10|]. split.
    { intros i Hi. subst DL'. rewrite arr_get_set. destruct (_ && _); [pose proof (wrap16_range' 0); lia | apply RDL5; exact Hi]. }
    split; [subst DL'; rewrite arr_len_set; exact LDL6|]. split.
    { intros i Hi. subst BC'. rewrite arr_get_fill. unfold arr_inb. rewrite LBC0.
      replace ((0 <=? i) && (i <? 0 + Z.max 0 16) && ((0 <=? i) && (i <? 16))) with true
        by (symmetry; rewrite !Bool.andb_true_iff, !Z.leb_le, !Z.ltb_lt; lia).
      lia. }
    split; [subst BC'; rewrite arr_len_fill; exact LBC0|]. split; [exact ROL2 | exact RSL2]. }
  assert (GIMG10 : shz s6a_segs m10 (EXP R6a t) (4 * (E - BASE))
                   /\ (STP R6a t <> 0 -> shz0 s6a_segs m10 (STP R6a t) (4 * BtA_2.slenA t))).
  { split.
    - apply (shz_agree s6a_segs _ mem m10 (EXP R6a t) (4 * (E - BASE)) ltac:(lia) ltac:(lia) WW10 DEX HEX).
    - intros Hs. exact (shz0_agree s6a_segs _ mem m10 _ _ WW10 (DST Hs) (HST Hs)). }
  carry Hfr10 R9. runf HGL10. rsplit.
  (* ---- f + 0x1034 .. f + 0x1544 | f + 0x12c8: gen_bitlen's first loop ---- *)
  destruct (BtA_15.g_loopA F mem0 mem S p PBL ds ra sp sa t RNG HH FC5 HP' 1 (K - 1) DP5 mc2 RFC6 LFC6 Hmc2
              ltac:(lia) LHP' (fun h Hh => PQH' h ltac:(lia)) 573%nat K R10 m10 m11 DL' BC' OL2 SL2 0 ltac:(lia) GI0 HZ10
              HGF10 GIMG10 HRT2 ltac:(lia) ltac:(lia) HOK1 ltac:(unfold BtA_12.GLR, BtA_12.GBASE; rprove))
    as (R11 & m12 & DL7 & BC7 & OL7 & SL7 & ovf & E7 & Hms11 & GI7 & HGL11 & Hovf & Hfr11).
  rewrite E7 in HS10. cbv beta iota in HS10. destruct HS10 as [HOK23 HLEN].
  assert (EGB0 : gen_bitlen (U FC5 DL5 HP' 1 (K - 1) DP5 (ds_bl_count ds) OL2 SL2 mc2) t
               = (if ovf =? 0 then U FC5 DL7 HP' 1 (K - 1) DP5 BC7 OL7 SL7 mc2
                  else gen_bitlen_loop3 (Z.to_nat ML) (gen_bitlen_loop2 573%nat (U FC5 DL7 HP' 1 (K - 1) DP5 BC7 OL7 SL7 mc2) ML ovf) t mc2 ML HEAP_SIZE)).
  { unfold gen_bitlen. rewrite !(bt_max_code ds t), !(bt_bl_count ds t), !(bt_set_bl_count ds t). change (MAX_BITS + 1) with 16.
    rewrite !(bt_heap_max ds t), !(bt_heap_get ds t). fold BC'. rewrite Eh1.
    rewrite !(bt_set_Len ds t), !(bt_heap_max ds t). replace (K - 1 + 1) with K by lia. fold DL'.
    rewrite E7. reflexivity. }
  carry Hfr11 R10. runf HGL11. rsplit.
  pose proof GI7 as (HC11 & _).
  (* ---- the overflow fix-up when ovf <> 0: f + 0x12c8 .. f + 0x1544; both ways out meet at f + 0x1544 ---- *)
  assert (HPH : exists R12 m13 DL8 BC8 OL8,
            gen_bitlen (U FC5 DL5 HP' 1 (K - 1) DP5 (ds_bl_count ds) OL2 SL2 mc2) t = U FC5 DL8 HP' 1 (K - 1) DP5 BC8 OL8 SL7 mc2
            /\ mstepsF s6a_segs RNG (mkst R11 (if ovf =? 0 then ((waddr! (AddrAU.f_build_tree + 0x1544)) : word)
                                            else ((waddr! (AddrAU.f_build_tree + 0x12c8)) : word)) m12 s6a_rom)
                       (mkst R12 ((waddr! (AddrAU.f_build_tree + 0x1544)) : word) m13 s6a_rom)
            /\ CI m10 m13 (U FC5 DL8 HP' 1 (K - 1) DP5 BC8 OL8 SL7 mc2)
            /\ (forall i, 0 <= i < tsize t -> 0 <= arr_get DL8 i < 65536) /\ arr_len DL8 = tsize t
            /\ (forall i, 0 <= i < 16 -> 0 <= arr_get BC8 i < 65536) /\ arr_len BC8 = 16
            /\ getr R12 21 = zw (S + 2976) /\ getr R12 27 = zw 2147450880 /\ getr R12 9 = zw sa
            /\ (forall r : reg, reg_in r CLOBW = false -> getr R12 r = getr R11 r)).
  { rewrite EGB0. destruct (Z.eqb_spec ovf 0) as [Co|Co].
    - pose proof GI7 as (_ & RDL7 & LDL7 & RBC7 & LBC7 & _).
      exists R11, m12, DL7, BC7, OL7. split; [reflexivity|]. split; [apply mstepsF_refl|]. split; [exact HC11|].
      split; [exact RDL7|]. split; [exact LDL7|]. split; [exact RBC7|]. split; [exact LBC7|].
      split; [assumption|]. split; [assumption|]. split; [assumption|].
      intros r _; reflexivity.
    - specialize (HOK23 Co). destruct HOK23 as [HOK2 HOK3].
      pose proof GI7 as (_ & RDL7 & LDL7 & RBC7 & LBC7 & ROL7 & RSL7).
      destruct (BtA_16.p1_setupA F mem0 mem S p PBL ds ra sp sa t RNG HH FC5 DL7 HP' DP5 mc2 R11 m12 ovf ltac:(lia)
                  ltac:(unfold BtA_12.GLR, BtA_12.GBASE; rprove))
        as (R12 & Hms12 & HH12 & Hfr12).
      destruct (BtA_16.p1_loopA F mem0 mem S p PBL ds ra sp sa t RNG HH FC5 DL7 HP' 1 (K - 1) DP5 OL7 SL7 mc2
                  573%nat R12 m10 m12 BC7 ovf ltac:(lia) HC11 HZ10 RBC7 LBC7 ltac:(lia) HOK2 HH12)
        as (R13 & m13 & BC8 & ovf' & E13 & Hms13 & HC13 & RBC8 & LBC8 & HH13 & Hfr13).
      rewrite E13 in HOK3 |- *.
      destruct (BtA_17.q2_entryA F mem0 mem S p PBL ds ra sp sa t RNG HH FC5 HP' 1 (K - 1) DP5 BC8 SL7 mc2 Hmc2
                  R13 m10 m13 DL7 OL7 ovf' (conj HC13 (conj RDL7 (conj LDL7 ROL7))) HGF10 HH13)
        as (R14 & Hms14 & HO14 & Hfr14).
      destruct (BtA_17.q2_loopA F mem0 mem S p PBL ds ra sp sa t RNG HH FC5 HP' 1 (K - 1) DP5 BC8 SL7 mc2 RFC6 LFC6 Hmc2
                  RBC8 LBC8 (Z.to_nat ML) ML R14 m10 m13 DL7 OL7 573 ltac:(lia) (conj HC13 (conj RDL7 (conj LDL7 ROL7)))
                  HZ10 ltac:(lia) ltac:(lia) HOK3 HO14)
        as (R15 & m15 & DL8 & OL8 & h' & E15 & Hms15 & GI15 & HO15 & Hfr15).
      pose proof GI15 as (HC15 & RDL8 & LDL8 & _).
      exists R15, m15, DL8, BC8, OL8. split; [exact E15|].
      split; [eapply mstepsF_trans; [exact Hms12|]; eapply mstepsF_trans; [exact Hms13|];
              eapply mstepsF_trans; [exact Hms14 | exact Hms15]|].
      split; [exact HC15|]. split; [exact RDL8|]. split; [exact LDL8|]. split; [exact RBC8|]. split; [exact LBC8|].
      runf HH12. runf HH13. runf HO14. runf HO15. rsplit.
      carry Hfr12 R11. carry Hfr13 R12. carry Hfr14 R13. carry Hfr15 R14.
      split; [assumption|]. split; [assumption|]. split; [assumption|].
      intros r Hr.
      rewrite (Hfr15 r) by (eapply reg_in_sub; [|exact Hr]; reflexivity).
      rewrite (Hfr14 r) by (eapply reg_in_sub; [|exact Hr]; reflexivity).
      rewrite (Hfr13 r) by (eapply reg_in_sub; [|exact Hr]; reflexivity).
      apply Hfr12. eapply reg_in_sub; [|exact Hr]; reflexivity. }
  destruct HPH as (R12 & m13 & DL8 & BC8 & OL8 & EGB & Hms12 & HC13 & RDL8 & LDL8 & RBC8 & LBC8 & Q21 & Q27 & Q9 & Hfr12).
  carry Hfr12 R11.
  assert (W0_13 : agree_out (WW FBa) m10 m13) by (eapply ag_step; [apply agree_out_refl | exact (proj1 (proj2 (proj2 HC13))) | incl]).
  assert (HLEN' : forall i, 0 <= i <= mc2 -> 0 <= arr_get DL8 i <= 15).
  { intros i Hi. pose proof (HLEN i Hi) as X. rewrite EGB, bt_Len in X. exact X. }
  assert (Hms013 : mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrAU.f_build_tree + 0xa8)) : word) mem s6a_rom)
                     (mkst R12 ((waddr! (AddrAU.f_build_tree + 0x1544)) : word) m13 s6a_rom)).
  { eapply mstepsF_trans; [exact Hms0|]. eapply mstepsF_trans; [exact Hms1|]. eapply mstepsF_trans; [exact Hms2|].
    eapply mstepsF_trans; [exact Hms3|]. eapply mstepsF_trans; [exact Hms4|]. eapply mstepsF_trans; [exact Hms5|].
    eapply mstepsF_trans; [exact Hms6|]. eapply mstepsF_trans; [exact Hms7|]. eapply mstepsF_trans; [exact Hms8|].
    eapply mstepsF_trans; [exact Hms9|]. eapply mstepsF_trans; [exact Hms10|].
    eapply mstepsF_trans; [exact Hms11 | exact Hms12]. }
  pose proof (grows_of RNG _ _ _ _ _ _ Hms013) as G013.
  assert (HFM13 : FBM m13 FBa) by (split; intros x Hx; apply G013; [apply MFB | apply MFS]; exact Hx).
  (* ---- f + 0x1544 .. f + 0x1830: gen_codes (      's part 21) ---- *)
  destruct (BtA_21.c_phaseGA F mem0 mem S p PBL ds ra sp sa t RNG HH R12 m10 m13 FC5 DL8 HP' 1 (K - 1) DP5 BC8 OL8 SL7 mc2
              Fv FBa HC13 HZ10 HGC10 RBC8 LBC8 Hmc2 RDL8 LDL8 HLEN' LFC6 HFB0 HFM13 Q21 Q27 Q9)
    as (R13 & m14 & FC9 & E14 & Hms13 & HC14 & HLG14 & HFM14 & HGB14 & HAG14 & Hfr13).
  exists R13, m14, mc2.
  split; [eapply mstepsF_trans; [exact Hms013 | exact Hms13]|].
  split.
  { replace (build_tree ds t) with (U FC9 DL8 HP' 1 (K - 1) DP5 BC8 OL8 SL7 mc2); [exact HC14|].
    symmetry. unfold build_tree. rewrite E0. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.BuildTree6u_1.X0. rewrite E1. cbv beta iota.
    rewrite E2. cbv beta iota. rewrite (bt_set_max_code ds t), !(bt_heap_len ds t), E4, E5.
    rewrite !(bt_heap_max ds t), !(bt_set_heap_max ds t), !(bt_heap_max ds t). unfold SMALLEST.
    rewrite !(bt_heap_get ds t), !(bt_heap_set ds t). fold HP'. rewrite EGB. exact E14. }
  split; [exact HLG14|]. split; [exact HFM14|]. split; [exact HGB14|].
  split.
  { eapply ag_step; [eapply ag_step; [exact WW10 | exact W0_13 | incl] | exact HAG14 | incl]. }
  intros r Hr.
  rewrite (Hfr13 r) by (eapply reg_in_sub; [|exact Hr]; reflexivity).
  rewrite (Hfr12 r) by exact Hr.
  rewrite (Hfr11 r) by (eapply reg_in_sub; [|exact Hr]; reflexivity).
  rewrite (Hfr10 r) by (eapply reg_in_sub; [|exact Hr]; reflexivity).
  rewrite (Hfr9 r) by (eapply reg_in_sub; [|exact Hr]; reflexivity).
  rewrite (Hfr8 r) by (eapply reg_in_sub; [|exact Hr]; reflexivity).
  rewrite (Hfr7 r) by (eapply reg_in_sub; [|exact Hr]; reflexivity).
  rewrite (Hfr6 r) by (eapply reg_in_sub; [|exact Hr]; reflexivity).
  rewrite (Hfr5 r) by (eapply reg_in_sub; [|exact Hr]; reflexivity).
  rewrite (Hfr4 r) by (eapply reg_in_sub; [|exact Hr]; reflexivity).
  rewrite (Hfr3 r) by (eapply reg_in_sub; [|exact Hr]; reflexivity).
  rewrite (Hfr2 r) by (eapply reg_in_sub; [|exact Hr]; reflexivity).
  rewrite (Hfr1 r) by (eapply reg_in_sub; [|exact Hr]; reflexivity).
  apply Hfr0. eapply reg_in_sub; [|exact Hr]; reflexivity.
  Qed.

(** bt_walkA_mid: a Qed cut of the lemma below (its tail at this point; the statement is the proof context there) *)
Lemma bt_walkA_mid :
  forall (regs : bvmap 5 (bv 64))
    (FBa : Z)
    (Fv : Z)
    (SPq : Z)
    (RFC0 : forall (i : Z) (_ : and (Z.le 0 i) (Z.lt i (tsize t))), and (Z.le 0 (@arr_get Z (tree_fc ds t) i)) (Z.lt (@arr_get Z (tree_fc ds t) i) 65536))
    (ROL0 : and (Z.le 0 (ds_opt_len ds)) (Z.lt (ds_opt_len ds) (Z.pow 2 64)))
    (RSL0 : and (Z.le 0 (ds_static_len ds)) (Z.lt (ds_static_len ds) (Z.pow 2 64)))
    (DL1 : arr)
    (HP1 : arr)
    (HL1 : Z)
    (DP1 : arr)
    (mc1 : Z)
    (HS1 : let '@pair _ _ s2 mc := build_tree_loop2 2 (bt_upd ds t (tree_fc ds t) DL1 HP1 HL1 573 DP1 (ds_bl_count ds) (ds_opt_len ds) (ds_static_len ds) (max_code ds t)) t mc1 in and (forall (i : Z) (_ : and (Z.le 1 i) (Z.le i (ds_heap_len (set_max_code s2 t mc)))), and (Z.le 0 (heap_get (set_max_code s2 t mc) i)) (Z.lt (heap_get (set_max_code s2 t mc) i) (tsize t))) (and (forall (i : Z) (_ : and (Z.le 0 i) (Z.lt i 573)), and (Z.le 0 (depth_get (set_max_code s2 t mc) i)) (Z.lt (depth_get (set_max_code s2 t mc) i) 256)) (and (forall (i : Z) (_ : and (Z.le 0 i) (Z.lt i (tsize t))), and (Z.le 0 (Freq (set_max_code s2 t mc) t i)) (Z.lt (Freq (set_max_code s2 t mc) t i) 65536)) (and (forall (h : Z) (_ : and (Z.le (Z.add (ds_heap_max (heap_set (set_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) (set_max_code s2 t mc) t (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) t (sd_elems t)) (Z.sub (ds_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) (set_max_code s2 t mc) t (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) t (sd_elems t))) 1)) (ds_heap_max (set_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) (set_max_code s2 t mc) t (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) t (sd_elems t)) (Z.sub (ds_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) (set_max_code s2 t mc) t (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) t (sd_elems t))) 1))) (heap_get (set_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) (set_max_code s2 t mc) t (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) t (sd_elems t)) (Z.sub (ds_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) (set_max_code s2 t mc) t (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) t (sd_elems t))) 1)) SMALLEST))) 1) h) (Z.lt h HEAP_SIZE)), and (Z.le 0 (heap_get (heap_set (set_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) (set_max_code s2 t mc) t (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) t (sd_elems t)) (Z.sub (ds_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) (set_max_code s2 t mc) t (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) t (sd_elems t))) 1)) (ds_heap_max (set_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) (set_max_code s2 t mc) t (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) t (sd_elems t)) (Z.sub (ds_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) (set_max_code s2 t mc) t (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) t (sd_elems t))) 1))) (heap_get (set_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) (set_max_code s2 t mc) t (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) t (sd_elems t)) (Z.sub (ds_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) (set_max_code s2 t mc) t (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) t (sd_elems t))) 1)) SMALLEST)) h)) (Z.lt (heap_get (heap_set (set_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) (set_max_code s2 t mc) t (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) t (sd_elems t)) (Z.sub (ds_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) (set_max_code s2 t mc) t (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) t (sd_elems t))) 1)) (ds_heap_max (set_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) (set_max_code s2 t mc) t (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) t (sd_elems t)) (Z.sub (ds_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) (set_max_code s2 t mc) t (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) t (sd_elems t))) 1))) (heap_get (set_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) (set_max_code s2 t mc) t (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) t (sd_elems t)) (Z.sub (ds_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) (set_max_code s2 t mc) t (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) t (sd_elems t))) 1)) SMALLEST)) h) (tsize t))) (and (forall (i : Z) (_ : and (Z.le 0 i) (Z.lt i (tsize t))), and (Z.le 0 (@arr_get Z (tree_dl (heap_set (set_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) (set_max_code s2 t mc) t (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) t (sd_elems t)) (Z.sub (ds_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) (set_max_code s2 t mc) t (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) t (sd_elems t))) 1)) (ds_heap_max (set_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) (set_max_code s2 t mc) t (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) t (sd_elems t)) (Z.sub (ds_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) (set_max_code s2 t mc) t (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) t (sd_elems t))) 1))) (heap_get (set_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) (set_max_code s2 t mc) t (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) t (sd_elems t)) (Z.sub (ds_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) (set_max_code s2 t mc) t (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) t (sd_elems t))) 1)) SMALLEST)) t) i)) (Z.lt (@arr_get Z (tree_dl (heap_set (set_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) (set_max_code s2 t mc) t (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) t (sd_elems t)) (Z.sub (ds_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) (set_max_code s2 t mc) t (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) t (sd_elems t))) 1)) (ds_heap_max (set_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) (set_max_code s2 t mc) t (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) t (sd_elems t)) (Z.sub (ds_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) (set_max_code s2 t mc) t (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) t (sd_elems t))) 1))) (heap_get (set_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) (set_max_code s2 t mc) t (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) t (sd_elems t)) (Z.sub (ds_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) (set_max_code s2 t mc) t (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) t (sd_elems t))) 1)) SMALLEST)) t) i) 65536)) (and (gb1_ok t mc 573 (set_Len (set_bl_count (heap_set (set_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) (set_max_code s2 t mc) t (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) t (sd_elems t)) (Z.sub (ds_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) (set_max_code s2 t mc) t (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) t (sd_elems t))) 1)) (ds_heap_max (set_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) (set_max_code s2 t mc) t (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) t (sd_elems t)) (Z.sub (ds_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) (set_max_code s2 t mc) t (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) t (sd_elems t))) 1))) (heap_get (set_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) (set_max_code s2 t mc) t (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) t (sd_elems t)) (Z.sub (ds_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) (set_max_code s2 t mc) t (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) t (sd_elems t))) 1)) SMALLEST)) (@arr_fill Z (ds_bl_count (heap_set (set_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) (set_max_code s2 t mc) t (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) t (sd_elems t)) (Z.sub (ds_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) (set_max_code s2 t mc) t (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) t (sd_elems t))) 1)) (ds_heap_max (set_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) (set_max_code s2 t mc) t (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) t (sd_elems t)) (Z.sub (ds_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) (set_max_code s2 t mc) t (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) t (sd_elems t))) 1))) (heap_get (set_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) (set_max_code s2 t mc) t (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) t (sd_elems t)) (Z.sub (ds_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) (set_max_code s2 t mc) t (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) t (sd_elems t))) 1)) SMALLEST))) 0 (Z.add MAX_BITS 1) 0)) t (heap_get (set_bl_count (heap_set (set_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) (set_max_code s2 t mc) t (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) t (sd_elems t)) (Z.sub (ds_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) (set_max_code s2 t mc) t (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) t (sd_elems t))) 1)) (ds_heap_max (set_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) (set_max_code s2 t mc) t (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) t (sd_elems t)) (Z.sub (ds_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) (set_max_code s2 t mc) t (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) t (sd_elems t))) 1))) (heap_get (set_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) (set_max_code s2 t mc) t (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) t (sd_elems t)) (Z.sub (ds_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) (set_max_code s2 t mc) t (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) t (sd_elems t))) 1)) SMALLEST)) (@arr_fill Z (ds_bl_count (heap_set (set_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) (set_max_code s2 t mc) t (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) t (sd_elems t)) (Z.sub (ds_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) (set_max_code s2 t mc) t (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) t (sd_elems t))) 1)) (ds_heap_max (set_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) (set_max_code s2 t mc) t (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) t (sd_elems t)) (Z.sub (ds_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) (set_max_code s2 t mc) t (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) t (sd_elems t))) 1))) (heap_get (set_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) (set_max_code s2 t mc) t (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) t (sd_elems t)) (Z.sub (ds_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) (set_max_code s2 t mc) t (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) t (sd_elems t))) 1)) SMALLEST))) 0 (Z.add MAX_BITS 1) 0)) (ds_heap_max (set_bl_count (heap_set (set_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) (set_max_code s2 t mc) t (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) t (sd_elems t)) (Z.sub (ds_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) (set_max_code s2 t mc) t (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) t (sd_elems t))) 1)) (ds_heap_max (set_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) (set_max_code s2 t mc) t (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) t (sd_elems t)) (Z.sub (ds_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) (set_max_code s2 t mc) t (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) t (sd_elems t))) 1))) (heap_get (set_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) (set_max_code s2 t mc) t (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) t (sd_elems t)) (Z.sub (ds_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) (set_max_code s2 t mc) t (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) t (sd_elems t))) 1)) SMALLEST)) (@arr_fill Z (ds_bl_count (heap_set (set_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) (set_max_code s2 t mc) t (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) t (sd_elems t)) (Z.sub (ds_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) (set_max_code s2 t mc) t (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) t (sd_elems t))) 1)) (ds_heap_max (set_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) (set_max_code s2 t mc) t (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) t (sd_elems t)) (Z.sub (ds_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) (set_max_code s2 t mc) t (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) t (sd_elems t))) 1))) (heap_get (set_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) (set_max_code s2 t mc) t (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) t (sd_elems t)) (Z.sub (ds_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) (set_max_code s2 t mc) t (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) t (sd_elems t))) 1)) SMALLEST))) 0 (Z.add MAX_BITS 1) 0)))) 0) (Z.add (ds_heap_max (set_Len (set_bl_count (heap_set (set_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) (set_max_code s2 t mc) t (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) t (sd_elems t)) (Z.sub (ds_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) (set_max_code s2 t mc) t (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) t (sd_elems t))) 1)) (ds_heap_max (set_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) (set_max_code s2 t mc) t (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) t (sd_elems t)) (Z.sub (ds_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) (set_max_code s2 t mc) t (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) t (sd_elems t))) 1))) (heap_get (set_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) (set_max_code s2 t mc) t (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) t (sd_elems t)) (Z.sub (ds_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) (set_max_code s2 t mc) t (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) t (sd_elems t))) 1)) SMALLEST)) (@arr_fill Z (ds_bl_count (heap_set (set_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) (set_max_code s2 t mc) t (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) t (sd_elems t)) (Z.sub (ds_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) (set_max_code s2 t mc) t (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) t (sd_elems t))) 1)) (ds_heap_max (set_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) (set_max_code s2 t mc) t (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) t (sd_elems t)) (Z.sub (ds_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) (set_max_code s2 t mc) t (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) t (sd_elems t))) 1))) (heap_get (set_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) (set_max_code s2 t mc) t (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) t (sd_elems t)) (Z.sub (ds_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) (set_max_code s2 t mc) t (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) t (sd_elems t))) 1)) SMALLEST))) 0 (Z.add MAX_BITS 1) 0)) t (heap_get (set_bl_count (heap_set (set_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) (set_max_code s2 t mc) t (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) t (sd_elems t)) (Z.sub (ds_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) (set_max_code s2 t mc) t (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) t (sd_elems t))) 1)) (ds_heap_max (set_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) (set_max_code s2 t mc) t (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) t (sd_elems t)) (Z.sub (ds_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) (set_max_code s2 t mc) t (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) t (sd_elems t))) 1))) (heap_get (set_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) (set_max_code s2 t mc) t (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) t (sd_elems t)) (Z.sub (ds_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) (set_max_code s2 t mc) t (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) t (sd_elems t))) 1)) SMALLEST)) (@arr_fill Z (ds_bl_count (heap_set (set_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) (set_max_code s2 t mc) t (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) t (sd_elems t)) (Z.sub (ds_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) (set_max_code s2 t mc) t (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) t (sd_elems t))) 1)) (ds_heap_max (set_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) (set_max_code s2 t mc) t (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) t (sd_elems t)) (Z.sub (ds_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) (set_max_code s2 t mc) t (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) t (sd_elems t))) 1))) (heap_get (set_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) (set_max_code s2 t mc) t (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) t (sd_elems t)) (Z.sub (ds_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) (set_max_code s2 t mc) t (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) t (sd_elems t))) 1)) SMALLEST))) 0 (Z.add MAX_BITS 1) 0)) (ds_heap_max (set_bl_count (heap_set (set_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) (set_max_code s2 t mc) t (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) t (sd_elems t)) (Z.sub (ds_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) (set_max_code s2 t mc) t (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) t (sd_elems t))) 1)) (ds_heap_max (set_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) (set_max_code s2 t mc) t (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) t (sd_elems t)) (Z.sub (ds_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) (set_max_code s2 t mc) t (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) t (sd_elems t))) 1))) (heap_get (set_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) (set_max_code s2 t mc) t (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) t (sd_elems t)) (Z.sub (ds_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) (set_max_code s2 t mc) t (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) t (sd_elems t))) 1)) SMALLEST)) (@arr_fill Z (ds_bl_count (heap_set (set_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) (set_max_code s2 t mc) t (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) t (sd_elems t)) (Z.sub (ds_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) (set_max_code s2 t mc) t (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) t (sd_elems t))) 1)) (ds_heap_max (set_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) (set_max_code s2 t mc) t (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) t (sd_elems t)) (Z.sub (ds_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) (set_max_code s2 t mc) t (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) t (sd_elems t))) 1))) (heap_get (set_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) (set_max_code s2 t mc) t (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) t (sd_elems t)) (Z.sub (ds_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) (set_max_code s2 t mc) t (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) t (sd_elems t))) 1)) SMALLEST))) 0 (Z.add MAX_BITS 1) 0)))) 0)) 1) 0) (and (let '@pair _ _ s10 ovf := gen_bitlen_loop1 573 (set_Len (set_bl_count (heap_set (set_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) (set_max_code s2 t mc) t (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) t (sd_elems t)) (Z.sub (ds_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) (set_max_code s2 t mc) t (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) t (sd_elems t))) 1)) (ds_heap_max (set_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) (set_max_code s2 t mc) t (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) t (sd_elems t)) (Z.sub (ds_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) (set_max_code s2 t mc) t (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) t (sd_elems t))) 1))) (heap_get (set_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) (set_max_code s2 t mc) t (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) t (sd_elems t)) (Z.sub (ds_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) (set_max_code s2 t mc) t (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) t (sd_elems t))) 1)) SMALLEST)) (@arr_fill Z (ds_bl_count (heap_set (set_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) (set_max_code s2 t mc) t (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) t (sd_elems t)) (Z.sub (ds_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) (set_max_code s2 t mc) t (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) t (sd_elems t))) 1)) (ds_heap_max (set_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) (set_max_code s2 t mc) t (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) t (sd_elems t)) (Z.sub (ds_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) (set_max_code s2 t mc) t (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) t (sd_elems t))) 1))) (heap_get (set_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) (set_max_code s2 t mc) t (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) t (sd_elems t)) (Z.sub (ds_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) (set_max_code s2 t mc) t (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) t (sd_elems t))) 1)) SMALLEST))) 0 (Z.add MAX_BITS 1) 0)) t (heap_get (set_bl_count (heap_set (set_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) (set_max_code s2 t mc) t (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) t (sd_elems t)) (Z.sub (ds_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) (set_max_code s2 t mc) t (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) t (sd_elems t))) 1)) (ds_heap_max (set_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) (set_max_code s2 t mc) t (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) t (sd_elems t)) (Z.sub (ds_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) (set_max_code s2 t mc) t (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) t (sd_elems t))) 1))) (heap_get (set_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) (set_max_code s2 t mc) t (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) t (sd_elems t)) (Z.sub (ds_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) (set_max_code s2 t mc) t (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) t (sd_elems t))) 1)) SMALLEST)) (@arr_fill Z (ds_bl_count (heap_set (set_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) (set_max_code s2 t mc) t (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) t (sd_elems t)) (Z.sub (ds_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) (set_max_code s2 t mc) t (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) t (sd_elems t))) 1)) (ds_heap_max (set_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) (set_max_code s2 t mc) t (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) t (sd_elems t)) (Z.sub (ds_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) (set_max_code s2 t mc) t (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) t (sd_elems t))) 1))) (heap_get (set_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) (set_max_code s2 t mc) t (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) t (sd_elems t)) (Z.sub (ds_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) (set_max_code s2 t mc) t (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) t (sd_elems t))) 1)) SMALLEST))) 0 (Z.add MAX_BITS 1) 0)) (ds_heap_max (set_bl_count (heap_set (set_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) (set_max_code s2 t mc) t (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) t (sd_elems t)) (Z.sub (ds_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) (set_max_code s2 t mc) t (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) t (sd_elems t))) 1)) (ds_heap_max (set_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) (set_max_code s2 t mc) t (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) t (sd_elems t)) (Z.sub (ds_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) (set_max_code s2 t mc) t (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) t (sd_elems t))) 1))) (heap_get (set_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) (set_max_code s2 t mc) t (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) t (sd_elems t)) (Z.sub (ds_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) (set_max_code s2 t mc) t (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) t (sd_elems t))) 1)) SMALLEST)) (@arr_fill Z (ds_bl_count (heap_set (set_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) (set_max_code s2 t mc) t (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) t (sd_elems t)) (Z.sub (ds_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) (set_max_code s2 t mc) t (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) t (sd_elems t))) 1)) (ds_heap_max (set_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) (set_max_code s2 t mc) t (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) t (sd_elems t)) (Z.sub (ds_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) (set_max_code s2 t mc) t (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) t (sd_elems t))) 1))) (heap_get (set_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) (set_max_code s2 t mc) t (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) t (sd_elems t)) (Z.sub (ds_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) (set_max_code s2 t mc) t (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) t (sd_elems t))) 1)) SMALLEST))) 0 (Z.add MAX_BITS 1) 0)))) 0) t mc (sd_extra_base t) (sd_max_length t) (Z.add (ds_heap_max (set_Len (set_bl_count (heap_set (set_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) (set_max_code s2 t mc) t (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) t (sd_elems t)) (Z.sub (ds_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) (set_max_code s2 t mc) t (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) t (sd_elems t))) 1)) (ds_heap_max (set_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) (set_max_code s2 t mc) t (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) t (sd_elems t)) (Z.sub (ds_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) (set_max_code s2 t mc) t (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) t (sd_elems t))) 1))) (heap_get (set_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) (set_max_code s2 t mc) t (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) t (sd_elems t)) (Z.sub (ds_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) (set_max_code s2 t mc) t (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) t (sd_elems t))) 1)) SMALLEST)) (@arr_fill Z (ds_bl_count (heap_set (set_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) (set_max_code s2 t mc) t (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) t (sd_elems t)) (Z.sub (ds_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) (set_max_code s2 t mc) t (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) t (sd_elems t))) 1)) (ds_heap_max (set_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) (set_max_code s2 t mc) t (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) t (sd_elems t)) (Z.sub (ds_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) (set_max_code s2 t mc) t (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) t (sd_elems t))) 1))) (heap_get (set_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) (set_max_code s2 t mc) t (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) t (sd_elems t)) (Z.sub (ds_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) (set_max_code s2 t mc) t (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) t (sd_elems t))) 1)) SMALLEST))) 0 (Z.add MAX_BITS 1) 0)) t (heap_get (set_bl_count (heap_set (set_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) (set_max_code s2 t mc) t (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) t (sd_elems t)) (Z.sub (ds_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) (set_max_code s2 t mc) t (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) t (sd_elems t))) 1)) (ds_heap_max (set_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) (set_max_code s2 t mc) t (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) t (sd_elems t)) (Z.sub (ds_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) (set_max_code s2 t mc) t (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) t (sd_elems t))) 1))) (heap_get (set_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) (set_max_code s2 t mc) t (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) t (sd_elems t)) (Z.sub (ds_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) (set_max_code s2 t mc) t (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) t (sd_elems t))) 1)) SMALLEST)) (@arr_fill Z (ds_bl_count (heap_set (set_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) (set_max_code s2 t mc) t (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) t (sd_elems t)) (Z.sub (ds_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) (set_max_code s2 t mc) t (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) t (sd_elems t))) 1)) (ds_heap_max (set_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) (set_max_code s2 t mc) t (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) t (sd_elems t)) (Z.sub (ds_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) (set_max_code s2 t mc) t (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) t (sd_elems t))) 1))) (heap_get (set_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) (set_max_code s2 t mc) t (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) t (sd_elems t)) (Z.sub (ds_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) (set_max_code s2 t mc) t (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) t (sd_elems t))) 1)) SMALLEST))) 0 (Z.add MAX_BITS 1) 0)) (ds_heap_max (set_bl_count (heap_set (set_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) (set_max_code s2 t mc) t (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) t (sd_elems t)) (Z.sub (ds_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) (set_max_code s2 t mc) t (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) t (sd_elems t))) 1)) (ds_heap_max (set_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) (set_max_code s2 t mc) t (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) t (sd_elems t)) (Z.sub (ds_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) (set_max_code s2 t mc) t (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) t (sd_elems t))) 1))) (heap_get (set_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) (set_max_code s2 t mc) t (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) t (sd_elems t)) (Z.sub (ds_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) (set_max_code s2 t mc) t (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) t (sd_elems t))) 1)) SMALLEST)) (@arr_fill Z (ds_bl_count (heap_set (set_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) (set_max_code s2 t mc) t (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) t (sd_elems t)) (Z.sub (ds_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) (set_max_code s2 t mc) t (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) t (sd_elems t))) 1)) (ds_heap_max (set_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) (set_max_code s2 t mc) t (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) t (sd_elems t)) (Z.sub (ds_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) (set_max_code s2 t mc) t (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) t (sd_elems t))) 1))) (heap_get (set_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) (set_max_code s2 t mc) t (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) t (sd_elems t)) (Z.sub (ds_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) (set_max_code s2 t mc) t (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) t (sd_elems t))) 1)) SMALLEST))) 0 (Z.add MAX_BITS 1) 0)))) 0)) 1) 0 in forall _ : not (@eq Z ovf 0), and (gb2_ok (sd_max_length t) 573 s10 ovf) (gb3_ok t mc (Z.to_nat (sd_max_length t)) (gen_bitlen_loop2 573 s10 (sd_max_length t) ovf) (sd_max_length t) HEAP_SIZE)) (forall (i : Z) (_ : and (Z.le 0 i) (Z.le i mc)), and (Z.le 0 (Len (gen_bitlen (heap_set (set_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) (set_max_code s2 t mc) t (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) t (sd_elems t)) (Z.sub (ds_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) (set_max_code s2 t mc) t (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) t (sd_elems t))) 1)) (ds_heap_max (set_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) (set_max_code s2 t mc) t (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) t (sd_elems t)) (Z.sub (ds_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) (set_max_code s2 t mc) t (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) t (sd_elems t))) 1))) (heap_get (set_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) (set_max_code s2 t mc) t (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) t (sd_elems t)) (Z.sub (ds_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) (set_max_code s2 t mc) t (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) t (sd_elems t))) 1)) SMALLEST)) t) t i)) (Z.le (Len (gen_bitlen (heap_set (set_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) (set_max_code s2 t mc) t (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) t (sd_elems t)) (Z.sub (ds_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) (set_max_code s2 t mc) t (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) t (sd_elems t))) 1)) (ds_heap_max (set_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) (set_max_code s2 t mc) t (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) t (sd_elems t)) (Z.sub (ds_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) (set_max_code s2 t mc) t (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) t (sd_elems t))) 1))) (heap_get (set_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) (set_max_code s2 t mc) t (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) t (sd_elems t)) (Z.sub (ds_heap_max (build_tree_loop4 573 (build_tree_loop3 (Z.to_nat (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) (set_max_code s2 t mc) t (Z.div (ds_heap_len (set_max_code s2 t mc)) 2)) t (sd_elems t))) 1)) SMALLEST)) t) t i) 15)))))))))
    (HSD : shz0 s6a_segs mem (SDAa t) 32)
    (HST : forall _ : not (@eq Z (STP R6a t) 0), shz0 s6a_segs mem (STP R6a t) (Z.mul 4 (BtA_2.slenA t)))
    (HEX : shz s6a_segs mem (EXP R6a t) (Z.mul 4 (Z.sub (sd_elems t) (sd_extra_base t))))
    (HRT : RtCellsA.rt_cellsA mem)
    (HSPq : and (Z.le (Z.sub sa 96) SPq) (Z.le SPq sa))
    (HFB0 : BtA_18.FBF F S p PBL sa RNG FBa)
    (HFM : BtA_18.FBM mem FBa)
    (HRI : rng RNG 65536 (Z.sub 6533120 65536))
    (HRD : rng RNG (Z.add (Z.div AddrAU.d_static_l_desc (Z.pow 2 3)) 2147450880) 25)
    (HRT2 : rng RNG (Z.add (Z.div AddrAU.d__dist_code (Z.pow 2 3)) 2147450880) 425)
    (HC280 : cell s6a_segs mem (Z.add sa 280) 8 S)
    (R0 : bvmap 5 (bv 64))
    (R1 : bvmap 5 (bv 64))
    (P9 : @eq (bv 64) (getr R1 9) (zw sa))
    (P27 : @eq (bv 64) (getr R1 27) (zw 2147450880))
    (P2 : @eq (bv 64) (getr R1 2) (zw SPq))
    (HFv : and (Z.le 0 Fv) (Z.lt Fv (Z.pow 2 64)))
    (He : and (Z.le 19 (sd_elems t)) (Z.le (sd_elems t) 286))
    (Hte : @eq Z (tsize t) (Z.add (Z.mul 2 (sd_elems t)) 1))
    (Htt' : and (Z.le 212 (toff t)) (and (Z.le (Z.add (toff t) (Z.mul 4 (tsize t))) 2904) (and (Z.le 1 (tsize t)) (Z.le (tsize t) 573))))
    (Hml : and (Z.le 7 (sd_max_length t)) (Z.le (sd_max_length t) 15))
    (Hsa' : and (@eq Z (Z.modulo sa 32) 0) (and (Z.le (Z.sub sp 511) sa) (Z.le sa (Z.sub sp 480))))
    (Hsp' : and (Z.le TreesApiF6a.BT_FRAME6a sp) (Z.le sp (Z.pow 2 63)))
    (HFf : sub_franges F (Z.sub sp TreesApiF6a.BT_FRAME6a) TreesApiF6a.BT_FRAME6a)
    (MF0 : mapped mem (Z.sub sp TreesApiF6a.BT_FRAME6a) TreesApiF6a.BT_FRAME6a)
    (HfS : or (Z.le (Z.add S dsl_SIZE) (Z.sub sp TreesApiF6a.BT_FRAME6a)) (Z.le sp S))
    (HfP : or (Z.le (Z.add (p_pending_buf p) PBL) (Z.sub sp TreesApiF6a.BT_FRAME6a)) (Z.le sp (p_pending_buf p)))
    (HTL : tree_lens ds)
    (LFC0 : @eq Z (@arr_len Z (tree_fc ds t)) (tsize t))
    (LDL0 : @eq Z (@arr_len Z (tree_dl ds t)) (tsize t))
    (LBC0 : @eq Z (@arr_len Z (ds_bl_count ds)) 16)
    (LHP0 : @eq Z (@arr_len Z (ds_heap ds)) 573)
    (LDP0 : @eq Z (@arr_len Z (ds_depth ds)) 573)
    (H32 : @eq Z (Z.modulo FBa 32) 0)
    (Himg : Z.le AddrAU.img_hi FBa)
    (HAFB : amem_rng FBa 96)
    (Ap1 : apz S 5968 FBa 96)
    (Ap2 : apz (p_pending_buf p) PBL FBa 96)
    (Ap3 : apz FBa 96 sa 376)
    (Ap4 : apz S 5968 (Z.add (Z.div FBa (Z.pow 2 3)) 2147450880) 12)
    (Ap5 : apz (p_pending_buf p) PBL (Z.add (Z.div FBa (Z.pow 2 3)) 2147450880) 12)
    (HFB : sub_franges F FBa 96)
    (HFBs : sub_franges F (Z.add (Z.div FBa (Z.pow 2 3)) 2147450880) 12)
    (RFB : rng RNG FBa 96)
    (RFBs : rng RNG (Z.add (Z.div FBa (Z.pow 2 3)) 2147450880) 12)
    (MFB : mapped mem FBa 96)
    (MFS : mapped mem (Z.add (Z.div FBa (Z.pow 2 3)) 2147450880) 12)
    (HSB : shbase_ok s6a_segs mem)
    (HFBa : and (Z.le 0 FBa) (Z.lt FBa (Z.pow 2 63)))
    (RSD : and (Z.le AddrAU.d_static_l_desc (SDAa t)) (Z.le (Z.add (SDAa t) 32) (Z.add AddrAU.d_static_bl_desc 32)))
    (REX : and (Z.le AddrAU.d_extra_lbits (EXP R6a t)) (and (Z.le (Z.add (EXP R6a t) (Z.mul 4 (Z.sub (sd_elems t) (sd_extra_base t)))) (Z.add AddrAU.d_extra_blbits 76)) (Z.le 19 (Z.sub (sd_elems t) (sd_extra_base t)))))
    (RSL1 : Z.le 1 (BtA_2.slenA t))
    (DSD : disj_franges (WW FBa) (shadow_of (SDAa t)) (Z.of_nat (nshz (SDAa t) 32)))
    (DST : forall _ : not (@eq Z (STP R6a t) 0), disj_franges (WW FBa) (shadow_of (STP R6a t)) (Z.of_nat (nshz (STP R6a t) (Z.mul 4 (BtA_2.slenA t)))))
    (DEX : disj_franges (WW FBa) (shadow_of (EXP R6a t)) (Z.of_nat (nshz (EXP R6a t) (Z.mul 4 (Z.sub (sd_elems t) (sd_extra_base t))))))
    (DSS : disj_franges (WW FBa) (shadow_of S) (Z.of_nat (nshz S dsl_SIZE)))
    (E0 : @eq deflate_state (set_heap_max (set_heap_len ds 0) HEAP_SIZE) (BuildTree6u_1.X0 ds t))
    (m1 : forall _ : bv 64, option (bv 8))
    (Hms0 : mstepsF s6a_segs RNG (@mkst fx regs (waddr! (AddrAU.f_build_tree + 0xa8)) mem s6a_rom) (@mkst fx R0 (waddr! (AddrAU.f_build_tree + 0x2b8)) m1 s6a_rom))
    (HC0 : BtA_1.CI F mem0 S p PBL sp sa m1 m1 (BuildTree6u_1.X0 ds t))
    (G7 : @eq (bv 64) (getr R1 15) (zw (sd_elems t)))
    (G9 : @eq (bv 64) (getr R1 5) (zw (Z.add S 3008)))
    (G10 : @eq (bv 64) (getr R1 28) (zw 7))
    (G11 : @eq (bv 64) (getr R1 29) (zw 573))
    (G12 : @eq (bv 64) (getr R1 30) (zw (Z.lxor (Z.add S 3008) (-1))))
    (G13 : @eq (bv 64) (getr R1 31) (zw (Z.add S 5308)))
    (G14 : @eq (bv 64) (getr R1 18) (zw (Z.lxor (Z.add S 5308) (-1))))
    (G15 : @eq (bv 64) (getr R1 19) (zw 572))
    (G16 : @eq (bv 64) (getr R1 27) (zw 2147450880))
    (G17 : @eq (bv 64) (getr R1 9) (zw sa))
    (HR0 : @eq (bv 64) (getr R1 1) (zw (Z.add S (toff t))))
    (HLOC : BtA_1.LOC S sa t m1 Fv FBa)
    (G : @eq (bv 64) (getr R1 20) (zw (Z.add S 2047)))
    (G0 : @eq (bv 64) (getr R1 25) (zw 4))
    (G1 : @eq (bv 64) (getr R1 13) (zw (STP R6a t)))
    (HP0 : @eq (bv 64) (getr R1 12) (zw 4096))
    (HAG0 : agree_out (WP2 S sa FBa) mem m1)
    (Hfr0 : forall (r : bv 5) (_ : @eq bool (reg_in r CLOBP2) false), @eq (bv 64) (getr R0 r) (getr regs r))
    (W01 : agree_out (WW FBa) mem m1)
    (HZ1 : shz0 s6a_segs m1 S dsl_SIZE)
    (HZT1 : forall _ : not (@eq Z (STP R6a t) 0), shz0 s6a_segs m1 (STP R6a t) (Z.mul 4 (BtA_2.slenA t)))
    (m2 : forall _ : bv 64, option (bv 8))
    (E1 : @eq (prod deflate_state Z) (build_tree_loop1 (Z.to_nat (sd_elems t)) (bt_upd ds t (tree_fc ds t) (tree_dl ds t) (ds_heap ds) 0 573 (ds_depth ds) (ds_bl_count ds) (ds_opt_len ds) (ds_static_len ds) (max_code ds t)) t (sd_elems t) 0 (-1)) (@pair deflate_state Z (bt_upd ds t (tree_fc ds t) DL1 HP1 HL1 573 DP1 (ds_bl_count ds) (ds_opt_len ds) (ds_static_len ds) (max_code ds t)) mc1))
    (Hms1 : mstepsF s6a_segs RNG (@mkst fx R0 (waddr! (AddrAU.f_build_tree + 0x2b8)) m1 s6a_rom) (@mkst fx R1 (waddr! (AddrAU.f_build_tree + 0x3e0)) m2 s6a_rom))
    (HC1 : BtA_1.CI F mem0 S p PBL sp sa m1 m2 (bt_upd ds t (tree_fc ds t) DL1 HP1 HL1 573 DP1 (ds_bl_count ds) (ds_opt_len ds) (ds_static_len ds) (max_code ds t)))
    (G2 : @eq (bv 64) (getr R1 17) (zw (sd_elems t)))
    (G3 : @eq (bv 64) (getr R1 16) (zw (sd_elems t)))
    (G4 : @eq (bv 64) (getr R1 10) (zw (Z.add (Z.add S (toff t)) (Z.mul 4 (sd_elems t)))))
    (G5 : @eq (bv 64) (getr R1 6) (zw (Z.add (Z.add (Z.add S (toff t)) (Z.mul 4 (sd_elems t))) 2)))
    (G6 : @eq (bv 64) (getr R1 7) (zw (Z.add (Z.mul 4 (sd_elems t)) 2)))
    (G8 : @eq (bv 64) (getr R1 15) (zw (sd_elems t)))
    (G18 : @eq (bv 64) (getr R1 14) (zw mc1))
    (G19 : @eq (bv 64) (getr R1 5) (zw (Z.add S 3008)))
    (G20 : @eq (bv 64) (getr R1 28) (zw 7))
    (G21 : @eq (bv 64) (getr R1 29) (zw 573))
    (G22 : @eq (bv 64) (getr R1 30) (zw (Z.lxor (Z.add S 3008) (-1))))
    (G23 : @eq (bv 64) (getr R1 31) (zw (Z.add S 5308)))
    (G24 : @eq (bv 64) (getr R1 18) (zw (Z.lxor (Z.add S 5308) (-1))))
    (G25 : @eq (bv 64) (getr R1 19) (zw 572))
    (G26 : @eq (bv 64) (getr R1 27) (zw 2147450880))
    (G27 : @eq (bv 64) (getr R1 9) (zw sa))
    (HR1 : @eq (bv 64) (getr R1 1) (zw (Z.add S (toff t))))
    (Hhl1 : and (Z.le 0 HL1) (Z.le HL1 (sd_elems t)))
    (LDL1 : @eq Z (@arr_len Z DL1) (tsize t))
    (LHP1 : @eq Z (@arr_len Z HP1) 573)
    (LDP1 : @eq Z (@arr_len Z DP1) 573)
    (Hinv1 : or (and (@eq Z mc1 (-1)) (@eq Z HL1 0)) (and (and (Z.le 0 mc1) (Z.lt mc1 (sd_elems t))) (Z.le 1 HL1)))
    (Hfr1 : forall (r : bv 5) (_ : @eq bool (reg_in r CLOB1) false), @eq (bv 64) (getr R1 r) (getr R0 r))
    (R2 : bvmap 5 (bv 64))
    (mb : forall _ : bv 64, option (bv 8))
    (m3 : forall _ : bv 64, option (bv 8))
    (FC2 : arr)
    (HP2 : arr)
    (HL2 : Z)
    (DP2 : arr)
    (OL2 : Z)
    (SL2 : Z)
    (mc2 : Z)
    (E2 : @eq (prod deflate_state Z) (BuildTree6u_2.L2 t (bt_upd ds t (tree_fc ds t) DL1 HP1 HL1 573 DP1 (ds_bl_count ds) (ds_opt_len ds) (ds_static_len ds) (max_code ds t)) mc1) (@pair deflate_state Z (bt_upd ds t FC2 DL1 HP2 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 (max_code ds t)) mc2))
    (Hms2 : mstepsF s6a_segs RNG (@mkst fx R1 (waddr! (AddrAU.f_build_tree + 0x3e0)) m2 s6a_rom) (@mkst fx R2 (waddr! (AddrAU.f_build_tree + 0x614)) m3 s6a_rom))
    (HC2 : BtA_1.CI F mem0 S p PBL sp sa mb m3 (bt_upd ds t FC2 DL1 HP2 HL2 573 DP2 (ds_bl_count ds) OL2 SL2 (max_code ds t)))
    (HZb : shz0 s6a_segs mb S dsl_SIZE)
    (HLOCb : BtA_1.LOC S sa t mb Fv FBa)
    (HLOC2b : BtA_2.LOC2 S sa t mb)
    (HZTb : forall _ : not (@eq Z (STP R6a t) 0), shz0 s6a_segs mb (STP R6a t) (Z.mul 4 (BtA_2.slenA t)))
    (HAGb : agree_out (@cons (prod Z Z) (@pair Z Z S dsl_SIZE) (@cons (prod Z Z) (@pair Z Z sa 376) (@nil (prod Z Z)))) m2 mb)
    (HD2 : BtA_3.DREGS S sa t R2 HL2 mc2)
    (Hhl2 : and (Z.le 2 HL2) (Z.le HL2 (sd_elems t)))
    (Hmc2 : and (Z.le 0 mc2) (Z.lt mc2 (sd_elems t)))
    (LFC2 : @eq Z (@arr_len Z FC2) (tsize t))
    (LHP2 : @eq Z (@arr_len Z HP2) 573)
    (LDP2 : @eq Z (@arr_len Z DP2) 573)
    (ROL2 : and (Z.le 0 OL2) (Z.lt OL2 (Z.pow 2 64)))
    (RSL2 : and (Z.le 0 SL2) (Z.lt SL2 (Z.pow 2 64)))
    (Hfr2 : forall (r : bv 5) (_ : @eq bool (reg_in r BtA_22.CLOBPK) false), @eq (bv 64) (getr R2 r) (getr R1 r)),
  @ex (bvmap 5 (bv 64)) (fun R : bvmap 5 (bv 64) => @ex (forall _ : bv 64, option (bv 8)) (fun m' : forall _ : bv 64, option (bv 8) => @ex Z (fun mc : Z => and (mstepsF s6a_segs RNG (@mkst fx regs (waddr! (AddrAU.f_build_tree + 0xa8)) mem s6a_rom) (@mkst fx R (waddr! (AddrAU.f_build_tree + 0x1830)) m' s6a_rom)) (and (BtA_18.CIN F mem0 S p PBL sp FBa m' m' (build_tree ds t)) (and (BtA_18.GCF S sa t m' Fv FBa mc) (and (BtA_18.FBM m' FBa) (and (BtA_18.GCB S sa t R FBa mc) (and (agree_out (WW FBa) mem m') (forall (r : bv 5) (_ : @eq bool (reg_in r CLOBW) false), @eq (bv 64) (getr R r) (getr regs r)))))))))).
Proof using Htt HIMG HHI Hsa HAF HAS HSZ0 HRC0 HBR0 Hcf HFS HH ra.
  intros regs FBa Fv SPq RFC0 ROL0 RSL0 DL1 HP1 HL1 DP1 mc1 HS1 HSD HST HEX HRT HSPq HFB0 HFM HRI HRD HRT2 HC280 R0 R1 P9 P27 P2 HFv He Hte Htt' Hml Hsa' Hsp' HFf MF0 HfS HfP HTL LFC0 LDL0 LBC0 LHP0 LDP0 H32 Himg HAFB Ap1 Ap2 Ap3 Ap4 Ap5 HFB HFBs RFB RFBs MFB MFS HSB HFBa RSD REX RSL1 DSD DST DEX DSS E0 m1 Hms0 HC0 G7 G9 G10 G11 G12 G13 G14 G15 G16 G17 HR0 HLOC G G0 G1 HP0 HAG0 Hfr0 W01 HZ1 HZT1 m2 E1 Hms1 HC1 G2 G3 G4 G5 G6 G8 G18 G19 G20 G21 G22 G23 G24 G25 G26 G27 HR1 Hhl1 LDL1 LHP1 LDP1 Hinv1 Hfr1 R2 mb m3 FC2 HP2 HL2 DP2 OL2 SL2 mc2 E2 Hms2 HC2 HZb HLOCb HLOC2b HZTb HAGb HD2 Hhl2 Hmc2 LFC2 LHP2 LDP2 ROL2 RSL2 Hfr2.
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.BuildTree6u_2.L2 in E2. rewrite E2 in HS1. cbv beta iota zeta in HS1.
  rewrite (bt_set_max_code ds t) in HS1. rewrite !(bt_heap_len ds t) in HS1.
  destruct HS1 as (Hheap3 & Hdepth3 & Hfreq3 & HS4).
  assert (PQ2 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.BuildTree6u_pq.PQ t HL2 HP2).
  { intros i Hi. pose proof (Hheap3 i Hi) as X. rewrite bt_heap_get in X. exact X. }
  assert (RDP2 : forall i, 0 <= i < 573 -> 0 <= arr_get DP2 i < 256).
  { intros i Hi. pose proof (Hdepth3 i Hi) as X. rewrite bt_depth_get in X. exact X. }
  assert (RFC2 : forall i, 0 <= i < tsize t -> 0 <= arr_get FC2 i < 65536).
  { intros i Hi. pose proof (Hfreq3 i Hi) as X. rewrite bt_Freq in X. exact X. }
  assert (W0b : agree_out (WW FBa) mem mb).
  { eapply ag_step; [eapply ag_step; [exact W01 | exact (proj1 (proj2 (proj2 HC1))) | incl] | exact HAGb | incl]. }
  carry Hfr2 R1. runf HD2. rsplit.
  exact (bt_walkA_tl regs FBa Fv SPq RFC0 ROL0 RSL0 DL1 HP1 HL1 DP1 mc1 FC2 HP2 HL2 DP2 OL2 SL2 mc2 Hheap3 Hdepth3 Hfreq3 HS4 HSD HST HEX HRT HSPq HFB0 HFM HRI HRD HRT2 HC280 R0 R1 R2 P9 P27 P2 HFv He Hte Htt' Hml Hsa' Hsp' HFf MF0 HfS HfP HTL LFC0 LDL0 LBC0 LHP0 LDP0 H32 Himg HAFB Ap1 Ap2 Ap3 Ap4 Ap5 HFB HFBs RFB RFBs MFB MFS HSB HFBa RSD REX RSL1 DSD DST DEX DSS E0 m1 Hms0 HC0 G16 G17 HR0 HLOC G G0 G1 HAG0 Hfr0 W01 HZ1 HZT1 m2 E1 Hms1 HC1 G26 G27 HR1 Hhl1 LDL1 LHP1 LDP1 Hinv1 Hfr1 mb m3 E2 Hms2 HC2 HZb HLOCb HLOC2b HZTb HAGb G2 G3 G4 G5 G6 HD2 Hhl2 Hmc2 LFC2 LHP2 LDP2 ROL2 RSL2 Hfr2 PQ2 RDP2 RFC2 W0b).
Qed.

Lemma bt_walkA : forall regs FBa Fv SPq,
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.GenBitlenModel.bt_safe ds t ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs mem (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TreesRodA6a.SDAa t) 32 -> (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.TreesRod.STP OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TreesRod6a.R6a t <> 0 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs mem (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.TreesRod.STP OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TreesRod6a.R6a t) (4 * OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.BtA_2.slenA t)) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs mem (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.TreesRod.EXP OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TreesRod6a.R6a t) (4 * (E - BASE)) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.rt_cellsA mem ->
  sa - 96 <= SPq <= sa ->
  FBF FBa -> FBM mem FBa ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG AddrAU.img_lo (AddrAU.img_hi - AddrAU.img_lo) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (AddrAU.d_static_l_desc / 2 ^ 3 + 2147450880) 25 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (AddrAU.d__dist_code / 2 ^ 3 + 2147450880) 425 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs mem (sa + 280) 8 S ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 14 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw FBa -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw Fv -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 9 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw sa -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 18 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.BuildTreeLib.dsc_off t) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 27 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw 2147450880 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 2 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw SPq -> 0 <= Fv < 2 ^ 64 ->
  exists R m' mc,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_build_tree + 0xa8)) : word) mem OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
            (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_build_tree + 0x1830)) : word) m' OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ CIN FBa m' m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Trees.build_tree ds t) /\ GCF m' Fv FBa mc /\ FBM m' FBa /\ GCB R FBa mc
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.agree_out (WW FBa) mem m'
    /\ (forall r : reg, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r CLOBW = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs r).
Proof using Htt HIMG HHI Hsa HAF HAS HSZ0 HRC0 HBR0 Hcf HFS HH ra.
  intros regs FBa Fv SPq HSAFE HSD HST HEX HRT HSPq HFB0 HFM HRI HRD HRT2 HC280 P14 P10 P9 P18 P27 P2 HFv.
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.BuildTree6u_1.elems_range t) as He. pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.BuildTree6u_1.tsize_elems t) as Hte.
  pose proof Htt as Htt'. pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.BuildTree6u_6.ml_range t) as Hml.
  pose proof Hsa as Hsa'.
  pose proof Hcf as (Hsp' & HFf & MF0 & HfS & HfP).
  pose proof (BR_out _ _ _ _ _ _ _ _ _ _ _ HBR0) as (_ & _ & HTL & _).
  pose proof (tree_lens_fc ds t HTL) as LFC0. pose proof (tree_lens_dl ds t HTL) as LDL0.
  pose proof HTL as (_ & _ & _ & _ & _ & _ & LBC0 & LHP0 & LDP0).
  pose proof HFB0 as (H32 & Himg & HAFB & Ap1 & Ap2 & Ap3 & Ap4 & Ap5 & HFB & HFBs & RFB & RFBs).
  pose proof HFM as (MFB & MFS).
  pose proof HRT as (HSB & _).
  assert (HFBa : 0 <= FBa < 2 ^ 63) by (unfold amem_rng, SHB, HIGHMEM_LO in HAFB; lia).
  (* the walk's write summary keeps the image's shadow and the state's *)
  pose proof SDA_rngA as RSD. pose proof EXP_rngW as REX. pose proof slen_posA as RSL1.
  assert (DSD : disj_franges (WW FBa) (shadow_of (SDAa t)) (Z.of_nat (nshz (SDAa t) 32))).
  { apply ww_disj; [exact HFB0 | unfold amem_rng, SHB; lia | lia | unfold apz; lia]. }
  assert (DST : STP R6a t <> 0 -> disj_franges (WW FBa) (shadow_of (STP R6a t)) (Z.of_nat (nshz (STP R6a t) (4 * BtA_2.slenA t)))).
  { intros Hs. pose proof (BtA_2.STP_rodA t Hs) as RST.
    apply ww_disj; [exact HFB0 | unfold amem_rng, SHB; lia | lia | unfold apz; lia]. }
  assert (DEX : disj_franges (WW FBa) (shadow_of (EXP R6a t)) (Z.of_nat (nshz (EXP R6a t) (4 * (E - BASE))))).
  { apply ww_disj; [exact HFB0 | unfold amem_rng, SHB; lia | lia | unfold apz; lia]. }
  assert (DSS : disj_franges (WW FBa) (shadow_of S) (Z.of_nat (nshz S dsl_SIZE))).
  { apply ww_disj; [exact HFB0 | exact HAS | unfold dsl_SIZE; lia | exact Ap1]. }

  destruct HSAFE as (RFC0 & ROL0 & RSL0 & HS1).
  assert (E0 : set_heap_max (set_heap_len ds 0) HEAP_SIZE = X0).
  { unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.BuildTree6u_1.X0. rewrite <- (bt_upd_self ds t) at 1. rewrite bt_set_heap_len, bt_set_heap_max. reflexivity. }
  rewrite E0 in HS1. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.BuildTree6u_1.X0 in HS1.
  (* ---- f + 0xa8 .. f + 0x2b8: the frame's header, its shadow, the spills ---- *)
  destruct (BtA_1.pro2 F mem0 mem S p PBL ds ra sp sa t RNG HH regs mem FBa Fv
              HBR0 HRC0 HSZ0 HSD MF0 ltac:(eapply mapped_sub; [exact MFB | lia | lia]) MFS H32 Himg HAFB Ap1 Ap2 Ap3
              Ap4 Ap5 ltac:(eapply sub_franges_mono; [exact HFB | lia | lia]) HFBs
              ltac:(eapply rng_sub; [exact RFB | lia | lia]) RFBs HRI HRD HC280 P14 P10 P9 P18 P27 HFv)
    as (R0 & m1 & Hms0 & HC0 & HR0 & HLOC & HP0 & HAG0 & Hfr0).
  assert (W01 : agree_out (WW FBa) mem m1) by (eapply ag_step; [apply agree_out_refl | exact HAG0 | incl]).
  assert (HZ1 : shz0 s6a_segs m1 S dsl_SIZE) by exact (shz0_agree s6a_segs _ mem m1 S dsl_SIZE W01 DSS HSZ0).
  assert (HZT1 : STP R6a t <> 0 -> shz0 s6a_segs m1 (STP R6a t) (4 * BtA_2.slenA t))
    by (intros Hs; exact (shz0_agree s6a_segs _ mem m1 _ _ W01 (DST Hs) (HST Hs))).
  carry Hfr0 regs.
  runf HR0. runf HP0. rsplit.
  (* ---- f + 0x2b8 .. f + 0x3e0: the heap build ---- *)
  destruct (BtA_1.l1_loop F mem0 mem S p PBL ds ra sp sa t RNG HH (tree_fc ds t) (ds_bl_count ds) 573 (ds_opt_len ds)
              (ds_static_len ds) (max_code ds t) RFC0 (Z.to_nat E) 0 R0 m1 m1 (tree_dl ds t) (ds_heap ds) 0 (ds_depth ds) (-1)
              Fv FBa ltac:(lia) ltac:(lia) ltac:(lia) ltac:(left; split; reflexivity) LDL0 LHP0 LDP0 HC0 HZ1 HLOC
              ltac:(unfold BtA_1.L1REGS; rprove))
    as (R1 & m2 & DL1 & HP1 & HL1 & DP1 & mc1 & E1 & Hms1 & HC1 & HR1 & Hhl1 & LDL1 & LHP1 & LDP1 & Hinv1 & Hfr1).
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.BuildTree6u_1.L1 in E1. rewrite Z.sub_0_r in E1.
  rewrite E1 in HS1. cbv beta iota in HS1.
  carry Hfr1 R0. runf HR1. rsplit.
  (* ---- f + 0x3e0 .. f + 0x614: the pkzip phase (      's part 22: it re-bases to mb) ---- *)
  destruct (BtA_22.pk_phaseA F mem0 mem S p PBL ds ra sp sa t RNG HH R1 m1 m2 (tree_fc ds t) DL1 HP1 HL1 573 DP1
              (ds_bl_count ds) (ds_opt_len ds) (ds_static_len ds) (max_code ds t) mc1 Fv FBa
              HC1 HZ1 HLOC HZT1 HRI HRT2 Hhl1 Hinv1 LFC0 LHP1 LDP1 ROL0 RSL0
              ltac:(unfold BtA_1.L1REGS; rprove) ltac:(unfold BtA_1.P2REGS; rprove))
    as (R2 & mb & m3 & FC2 & HP2 & HL2 & DP2 & OL2 & SL2 & mc2 & E2 & Hms2 & HC2 & HZb & HLOCb & HLOC2b & HZTb & HAGb
        & HD2 & Hhl2 & Hmc2 & LFC2 & LHP2 & LDP2 & ROL2 & RSL2 & Hfr2).
  exact (bt_walkA_mid regs FBa Fv SPq RFC0 ROL0 RSL0 DL1 HP1 HL1 DP1 mc1 HS1 HSD HST HEX HRT HSPq HFB0 HFM HRI HRD HRT2 HC280 R0 R1 P9 P27 P2 HFv He Hte Htt' Hml Hsa' Hsp' HFf MF0 HfS HfP HTL LFC0 LDL0 LBC0 LHP0 LDP0 H32 Himg HAFB Ap1 Ap2 Ap3 Ap4 Ap5 HFB HFBs RFB RFBs MFB MFS HSB HFBa RSD REX RSL1 DSD DST DEX DSS E0 m1 Hms0 HC0 G7 G9 G10 G11 G12 G13 G14 G15 G16 G17 HR0 HLOC G G0 G1 HP0 HAG0 Hfr0 W01 HZ1 HZT1 m2 E1 Hms1 HC1 G2 G3 G4 G5 G6 G8 G18 G19 G20 G21 G22 G23 G24 G25 G26 G27 HR1 Hhl1 LDL1 LHP1 LDP1 Hinv1 Hfr1 R2 mb m3 FC2 HP2 HL2 DP2 OL2 SL2 mc2 E2 Hms2 HC2 HZb HLOCb HLOC2b HZTb HAGb HD2 Hhl2 Hmc2 LFC2 LHP2 LDP2 ROL2 RSL2 Hfr2).
Qed.

End Walk.
End FXG.
