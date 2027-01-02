(*                     (                    ): r2 port of         D17b/D6A/TfA_1.v by           's relabel_a1 + repath_a1 (base md5         ); hand rows: the 11-15 image range literal (decimal; declines_a1) -> rng RNG AddrA.img_lo (AddrA.img_hi - AddrA.img_lo), the approved IMGLEN form; tf_fake_place's LowMem top and HighMem floor written by name (SHB - 4096, HIGHMEM_LO; same values on r2, addr-audit;                         , value identity by vm_compute in a never-published      ); proof rows: `unfold SHB, HIGHMEM_LO in FP.` after each of the 6 `pose proof tf_fake_place as FP.` (both are numeral Definitions on r2; lia then reads FP as the 11-15 literals); otherwise statements and proofs as 11-15. *)
(* reloc14 4406d09dba6f813c789ea08af2970fef *)
(*         (ASan trees.c,          ): _tr_flush_block on the dsl ASan image, part 1: the walk's premises (TFHa, the
   premises of TreesApiF6a.tr_flush_block_run6aF the blocks use), the ranges the run may write (GC: the state, the
   pending buffer, the frame window and strm->data_type, all client ranges; GFB: GC and build_tree's fake region with
   its shadow), the memory invariant FI, and what every memory inside FI keeps from the entry: the zero shadows, the
   runtime cells, the static tables' shadow, the frame window's shadow. F4 (         , tr_flush_block_run6aF r10):
   strm->data_type may lie inside a live fake frame (FakeOkA.fake_okA), inside build_tree's fake region, so FI also
   keeps the live blocks outside GK (the frame and GC; FrameA.fk_keep_out), from which strm->data_type's shadow and
   the post's keep follow. NEW. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel DSLayout BitsLib BuildTreeLib TreesRod.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import ZIface DeflateState Trees TreeModel SendModel GenBitlenModel CompressModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Mem Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require ABase AFake_iface AMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA StackA LayoutA RTlsA ShadowWrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require ShadowKitA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Segs6a DKBase6a TreesApi6a TrApi6a RtCellsA Callee6a CalleeF6a CalleeFk6a DeflKitA6a TreesRod6a TrInitApi6a FrameA BtFrameFk6a TreesRodA6a TreesApiF6a ShadowE1 ShadowSym.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require FrameHeapA BtA_23 BtA_25 BtA_26.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require FakeOkA BtKeepA.
Import ListNotations.
Local Open Scope Z_scope.
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.
Context {rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.RunConst.runConstT}.

(* the premises of tr_flush_block_run6aF the walk's blocks and calls use (the callee contracts and the heap predicate
   stay with the assembly) *)
Local Set Implicit Arguments.
Record TFHa (F : franges) (mem0 mem : word -> option byte) (S : Z) (p : ds_ptrs) (PBL : Z)
       (ds : deflate_state) (ra : word) (sp : Z) (buf : option Z) (bufp len last : Z)
       (RNG : footprint) (L : ABase.alayout) (LB : list ABase.ablock) : Prop := {
  tfa_ret : ret_ok ra;
  tfa_L : BRH F S p PBL;
  tfa_FS : sub_franges F S dsl_SIZE;
  tfa_br : BR6a F mem0 S p PBL mem ds;
  tfa_binv : BINV PBL ds;
  tfa_rod : trees_rod_clearA mem;
  tfa_last : 0 <= last <= 1;
  tfa_len : 0 <= len < 2 ^ 32;
  tfa_pbl : 0 < PBL;
  tfa_fr : call_frame F mem S (p_pending_buf p) PBL sp TFB_FRAME6a;
  tfa_src : fb_src6a F mem p ds buf bufp len;
  tfa_strm : fb_strm6a F mem S p PBL sp ds;
  tfa_ub : UBT S p;
  tfa_fk : forall x, in_franges (fake_out L) x -> in_franges F x;
  tfa_sf : S + dsl_SIZE <= ABase.al_fake L \/ ABase.al_fake L + AFake_iface.FAKESZ <= S;
  tfa_pf : p_pending_buf p + PBL <= ABase.al_fake L \/ ABase.al_fake L + AFake_iface.FAKESZ <= p_pending_buf p;
  tfa_fkb : ABase.ablk (ABase.al_fake L) (ABase.al_fake L + AFake_iface.FAKESZ);
  (* r10 (F4): strm->data_type apart from the fake region, or inside a live fake frame of LB *)
  tfa_tf : FakeOkA.fake_okA L LB (p_strm p + 88, 4);
  (* r10: every live block in the client windows (build_tree_run6aF r8 takes it) *)
  tfa_lbk : forall b, In b LB -> ABase.ablk (ABase.ab_addr b) (ABase.ab_addr b + ABase.ab_size b);
  tfa_lS : exists b, In b LB /\ ABase.ab_addr b <= S /\ S + dsl_SIZE <= ABase.ab_addr b + ABase.ab_size b;
  tfa_lP : exists b, In b LB /\ ABase.ab_addr b <= p_pending_buf p
                     /\ p_pending_buf p + PBL <= ABase.ab_addr b + ABase.ab_size b;
  tfa_lT : exists b, In b LB /\ ABase.ab_addr b <= p_strm p + 88 /\ p_strm p + 92 <= ABase.ab_addr b + ABase.ab_size b;
  tfa_rt : rt_cellsA mem;
  tfa_mi : Mem.mem_inv s6a_segs mem;
  tfa_sb : shbase_ok s6a_segs mem;
  tfa_shzS : shz0 s6a_segs mem S dsl_SIZE;
  tfa_shzP : shz0 s6a_segs mem (p_pending_buf p) PBL;
  tfa_amS : amem_rng S dsl_SIZE;
  tfa_amP : amem_rng (p_pending_buf p) PBL;
  tfa_rwS : rwin mem S dsl_SIZE;
  tfa_rwP : rwin mem (p_pending_buf p) PBL;
  tfa_tab : trees_tab_shz mem;
  tfa_img : forall x, in_franges F x -> ~ (IMG6A_LO <= x < IMG6A_HI);
  tfa_stk : stk_shz0 s6a_segs mem sp TFB_FRAME6a;
  tfa_stw : stk_shw s6a_segs mem sp TFB_FRAME6a;
  tfa_amF : amem_rng (sp - TFB_FRAME6a) TFB_FRAME6a;
  tfa_sp1 : ATOP + 4096 + TFB_FRAME6a <= sp;
  tfa_sp2 : sp <= ABase.al_top L;
  tfa_rI : rng RNG AddrA.img_lo (AddrA.img_hi - AddrA.img_lo);
  tfa_rF : rng RNG (sp - TFB_FRAME6a) TFB_FRAME6a;
  tfa_rFs : rng RNG (shadow_of (sp - TFB_FRAME6a)) (Z.of_nat (nshz (sp - TFB_FRAME6a) TFB_FRAME6a));
  tfa_rS : rng RNG S dsl_SIZE;
  tfa_rSs : rng RNG (shadow_of S) (Z.of_nat (nshz S dsl_SIZE));
  tfa_wS : win_shad_rng RNG S dsl_SIZE;
  tfa_rP : rng RNG (p_pending_buf p) PBL;
  tfa_wP : win_shad_rng RNG (p_pending_buf p) PBL;
  tfa_rPs : rng RNG (shadow_of (p_pending_buf p)) (Z.of_nat (nshz (p_pending_buf p) PBL));
  tfa_afk : AFake_iface.afake_rng L RNG;
  tfa_rT : rng RNG TAB_SH_LO (TAB_SH_HI - TAB_SH_LO);
  tfa_rD : rng RNG DESC_SH_LO (DESC_SH_HI - DESC_SH_LO);
  tfa_rM : rng RNG (p_strm p + 88) 4;
  tfa_rMs : rng RNG (shadow_of (p_strm p + 88)) 1;
  (* TreesApiF6a r9: the buffer's ranges only when buf is not Z_NULL (the stored path, its one reader, has buf) *)
  tfa_rB : match buf with None => True | Some _ => (len <> 0 -> rng RNG bufp len /\ win_shad_rng RNG bufp len) end }.
Local Unset Implicit Arguments.

(* an address in an 8-aligned range below / above a page-aligned fake region keeps its shadow byte apart *)
Lemma sh_div8_apart : forall a n b k, 0 <= a -> 0 <= b -> b mod 8 = 0 -> k mod 8 = 0 -> (a + n <= b \/ b + k <= a) ->
  forall x, a <= x < a + n -> ~ (b / 8 <= x / 8 < b / 8 + k / 8).
Proof. intros a n b k Ha Hb Hb8 Hk8 Hd x Hx Hin. Z.div_mod_to_equations. lia. Qed.

Section Walk.
Variables (F : franges) (mem0 mem : word -> option byte).
Variables (S : Z) (p : ds_ptrs) (PBL : Z) (ds : deflate_state) (ra : word) (sp : Z).
Variables (buf : option Z) (bufp len last : Z).
Variables (RNG : footprint) (L : ABase.alayout) (LB : list ABase.ablock).
Local Abbreviation PB := (p_pending_buf p).
Local Abbreviation SP := (sp - 112).
Local Abbreviation TM := (p_strm p + 88).
Local Abbreviation BRm := (BR6a F mem0 S p PBL).
Local Abbreviation FA := (ABase.al_fake L).

Hypothesis HH : TFHa F mem0 mem S p PBL ds ra sp buf bufp len last RNG L LB.

Let HLb : BRH F S p PBL := tfa_L HH.
Let HFS : sub_franges F S dsl_SIZE := tfa_FS HH.
Let Hcf : call_frame F mem S PB PBL sp TFB_FRAME6a := tfa_fr HH.
Let HUB : UBT S p := tfa_ub HH.
Let HSTRM : fb_strm6a F mem S p PBL sp ds := tfa_strm HH.

(* the ranges the walk (after its prologue) and its non-heap callees write: the state, the pending buffer, the
   callees' windows below the frame, strm->data_type; client ranges *)
Definition GC : franges := [(S, dsl_SIZE); (PB, PBL); (sp - TFB_FRAME6a, BT_FRAME6a); (TM, 4)].
(* and build_tree's fake region with its shadow *)
Definition GFB : franges := GC ++ fake_out L.
(* and the prologue's own frame *)
Definition GALL : franges := (SP, 112) :: GFB.
(* F4: the ranges outside which the live blocks keep their bytes: the prologue's frame and GC *)
Definition GK : franges := (SP, 112) :: GC.
(* ... and as the post states them (tr_flush_block_run6aF r10) *)
Definition WT : franges := [(S, dsl_SIZE); (PB, PBL); (sp - TFB_FRAME6a, TFB_FRAME6a); (TM, 4)].

(* m1: the memory after the prologue (which writes the frame [SP, sp) only) *)
Definition FI (m1 m : word -> option byte) (X : deflate_state) : Prop :=
  BRm m X /\ trees_rod_clearA m /\ agree_out GFB m1 m /\ mapped m (sp - TFB_FRAME6a) TFB_FRAME6a
  /\ mem_grows m1 m /\ agree_out [(SP, 112)] mem m1 /\ mem_grows mem m1
  /\ FrameA.fk_keep_out GK LB mem m.

Lemma tf_sp_hi : HIGHMEM_LO <= sp - TFB_FRAME6a /\ sp <= 2 ^ 47.
Proof.
  pose proof ATOP_range as AR. pose proof (tfa_amF HH) as X. pose proof (tfa_sp1 HH) as Y.
  unfold ATOP_MIN, ATOP_MAX, amem_rng, SHB, HIGHMEM_LO, TFB_FRAME6a, BT_FRAME6a in *. lia.
Qed.

Lemma tf_fake_place : (AddrA.img_hi <= FA /\ FA + AFake_iface.FAKESZ <= SHB - 4096)
  \/ (HIGHMEM_LO <= FA /\ FA + AFake_iface.FAKESZ <= ATOP).
Proof. pose proof (tfa_fkb HH) as H. unfold ABase.ablk, ABase.AIMG_HI, ABase.KLS in H. exact H. Qed.

Lemma tf_fa8 : FA mod 8 = 0.
Proof. unfold ABase.al_fake. apply Z.mod_divide; [lia|]. exists (512 * ABase.al_V L 406%nat). ring. Qed.

(* the facts of the ranges in one place *)
Lemma tf_ranges :
  (0 <= S /\ S + dsl_SIZE <= 2 ^ 63) /\ (0 <= PB /\ PB + PBL <= 2 ^ 63) /\ (S + dsl_SIZE <= PB \/ PB + PBL <= S)
  /\ amem_rng S dsl_SIZE /\ amem_rng PB PBL /\ amem_rng TM 4 /\ amem_rng (sp - TFB_FRAME6a) TFB_FRAME6a
  /\ (S + dsl_SIZE <= sp - TFB_FRAME6a \/ sp <= S) /\ (PB + PBL <= sp - TFB_FRAME6a \/ sp <= PB)
  /\ (S + dsl_SIZE <= TM \/ TM + 4 <= S) /\ (PB + PBL <= TM \/ TM + 4 <= PB)
  /\ (sp <= TM \/ TM + 4 <= sp - TFB_FRAME6a)
  /\ S mod 8 = 0 /\ 0 < PBL.
Proof.
  pose proof HLb as (HS & HP & HSP & _). pose proof Hcf as (_ & _ & _ & HfS & HfP).
  pose proof HSTRM as (_ & _ & _ & _ & _ & A1 & A2 & A3 & _ & A4).
  pose proof (tfa_amS HH) as AS. pose proof (tfa_amP HH) as AP. pose proof (tfa_amF HH) as AF.
  pose proof (ubt_S8 _ _ HUB) as U8. pose proof (tfa_pbl HH) as HPBL.
  repeat split; first [assumption | lia].
Qed.

Lemma gfb_in : forall x, in_franges GFB x ->
  (S <= x < S + dsl_SIZE) \/ (PB <= x < PB + PBL) \/ (sp - TFB_FRAME6a <= x < sp - TFB_FRAME6a + BT_FRAME6a)
  \/ (TM <= x < TM + 4)
  \/ (FA <= x < FA + AFake_iface.FAKESZ) \/ (shadow_of FA <= x < shadow_of FA + AFake_iface.FAKESZ / 8).
Proof.
  intros x Hx. unfold GFB, GC, fake_out in Hx. apply BtA_25.in_franges_app in Hx. cbn [in_franges] in Hx.
  destruct Hx as [[H|[H|[H|[H|[]]]]]|[H|[H|[]]]]; [left|right; left|right; right; left|right; right; right; left
    |right; right; right; right; left|right; right; right; right; right]; lia.
Qed.

Lemma gc_gfb : forall x, in_franges GC x -> in_franges GFB x.
Proof. intros x Hx. unfold GFB. apply BtA_25.in_franges_app. left. exact Hx. Qed.

Lemma gfb_gall : forall x, in_franges GFB x -> in_franges GALL x.
Proof. intros x Hx. right. exact Hx. Qed.

(* the own frame is apart from GFB *)
Lemma frame_gfb : forall x, SP <= x < sp -> ~ in_franges GFB x.
Proof.
  intros x Hx Hin. pose proof tf_ranges as (_ & _ & _ & _ & _ & _ & _ & HfS & HfP & _ & _ & HfT & _).
  pose proof tf_fake_place as FP. unfold SHB, HIGHMEM_LO in FP. pose proof tf_sp_hi as (SH1 & SH2). pose proof (tfa_sp1 HH) as SP1.
  pose proof ATOP_range as AR. unfold ATOP_MIN, ATOP_MAX in AR.
  destruct (gfb_in x Hin) as [H|[H|[H|[H|[H|H]]]]]; rewrite ?shadow_of_div in H;
    unfold AFake_iface.FAKESZ, TFB_FRAME6a, BT_FRAME6a, dsl_SIZE, HIGHMEM_LO in *; try lia.
  change (2 ^ 3) with 8 in H. Z.div_mod_to_equations. lia.
Qed.

Lemma gfb_F : forall x, in_franges GFB x -> in_franges F x.
Proof.
  intros x Hx. unfold GFB in Hx. apply BtA_25.in_franges_app in Hx. destruct Hx as [Hx|Hx]; [|exact (tfa_fk HH Hx)].
  pose proof HLb as (HS & HP & _ & _ & _ & _ & Hsb). pose proof Hcf as (_ & HFf & _).
  pose proof HSTRM as (_ & _ & _ & HTM & _).
  unfold GC in Hx. cbn [in_franges] in Hx. destruct Hx as [H|[H|[H|[H|[]]]]].
  - exact (HFS x H).
  - exact (Hsb x H).
  - apply HFf. unfold TFB_FRAME6a in *. lia.
  - exact (HTM x H).
Qed.

Lemma gfb_noimg : forall x, in_franges GFB x -> ~ (IMG6A_LO <= x < IMG6A_HI).
Proof. intros x Hx. exact (tfa_img HH (gfb_F x Hx)). Qed.

(* an amem_rng range [a, a + n) apart from the fake region: its shadow bytes miss GALL *)
Lemma gall_disj_sh : forall a n, amem_rng a n -> 0 < n -> (a + n <= FA \/ FA + AFake_iface.FAKESZ <= a) ->
  disj_franges GALL (shadow_of a) (Z.of_nat (nshz a n)).
Proof.
  intros a n Ha Hn Hfa y Hy Hin. pose proof tf_ranges as (_ & _ & _ & AS & AP & AT & AF & _).
  pose proof tf_fake_place as FP. unfold SHB, HIGHMEM_LO in FP. pose proof tf_fa8 as F8. pose proof tf_sp_hi as (SH1 & SH2).
  assert (AF1 : amem_rng (sp - TFB_FRAME6a) BT_FRAME6a) by (unfold amem_rng, TFB_FRAME6a, BT_FRAME6a in *; lia).
  assert (AF2 : amem_rng SP 112) by (unfold amem_rng, TFB_FRAME6a, BT_FRAME6a in *; lia).
  assert (Ha0 : 0 <= a) by (unfold amem_rng, SHB, HIGHMEM_LO in Ha; lia).
  assert (Hx : exists x, a <= x < a + n /\ shadow_of x = y).
  { exists (Z.max a (8 * (y - SHB))).
    unfold nshz in Hy. rewrite !Z.shiftr_div_pow2 in Hy by lia.
    rewrite Z2Nat.id in Hy by (Z.div_mod_to_equations; lia).
    unfold shadow_of in Hy |- *. rewrite !Z.shiftr_div_pow2 in Hy |- * by lia. change (2 ^ 3) with 8 in *.
    destruct (Z.max_spec a (8 * (y - SHB))) as [[Hm Hmx]|[Hm Hmx]]; rewrite Hmx.
    - split; [Z.div_mod_to_equations; lia|]. rewrite Z.mul_comm, Z.div_mul by lia. lia.
    - split; [Z.div_mod_to_equations; lia|]. Z.div_mod_to_equations. lia. }
  destruct Hx as (x & Hx & <-).
  destruct Hin as [H|Hin]; [exact (shadow_apart a n SP 112 x Ha AF2 Hx H)|].
  destruct (gfb_in _ Hin) as [H|[H|[H|[H|[H|H]]]]].
  - exact (shadow_apart a n S dsl_SIZE x Ha AS Hx H).
  - exact (shadow_apart a n PB PBL x Ha AP Hx H).
  - exact (shadow_apart a n _ _ x Ha AF1 Hx H).
  - exact (shadow_apart a n TM 4 x Ha AT Hx H).
  - assert (AFk : amem_rng FA AFake_iface.FAKESZ).
    { unfold amem_rng, SHB, HIGHMEM_LO, AFake_iface.FAKESZ in *. pose proof ATOP_range as AR.
      unfold ATOP_MIN, ATOP_MAX in AR. lia. }
    exact (shadow_apart a n _ _ x Ha AFk Hx H).
  - rewrite !shadow_of_div in H. change (2 ^ 3) with 8 in H.
    assert (FA0 : 0 <= FA) by lia.
    refine (sh_div8_apart a n FA AFake_iface.FAKESZ Ha0 FA0 F8 eq_refl Hfa x Hx _). lia.
Qed.

(* a shadow byte of [a, a + n) is the shadow of an address in it *)
Lemma sh_pre : forall a n y, 0 <= a -> 0 < n -> shadow_of a <= y < shadow_of a + Z.of_nat (nshz a n) ->
  exists x, a <= x < a + n /\ shadow_of x = y.
Proof.
  intros a n y Ha Hn Hy. exists (Z.max a (8 * (y - SHB))).
  unfold nshz in Hy. rewrite !Z.shiftr_div_pow2 in Hy by lia.
  rewrite Z2Nat.id in Hy by (Z.div_mod_to_equations; lia).
  unfold shadow_of in Hy |- *. rewrite !Z.shiftr_div_pow2 in Hy |- * by lia. change (2 ^ 3) with 8 in *.
  destruct (Z.max_spec a (8 * (y - SHB))) as [[Hm Hmx]|[Hm Hmx]]; rewrite Hmx.
  - split; [Z.div_mod_to_equations; lia|]. rewrite Z.mul_comm, Z.div_mul by lia. lia.
  - split; [Z.div_mod_to_equations; lia|]. Z.div_mod_to_equations. lia.
Qed.

(* an amem_rng range's shadow bytes miss GK (client ranges all) *)
Lemma gk_disj_sh : forall a n, amem_rng a n -> 0 < n -> disj_franges GK (shadow_of a) (Z.of_nat (nshz a n)).
Proof.
  intros a n Ha Hn y Hy Hin. pose proof tf_ranges as (_ & _ & _ & AS & AP & AT & AF & _).
  pose proof tf_sp_hi as (SH1 & SH2).
  assert (AF1 : amem_rng (sp - TFB_FRAME6a) BT_FRAME6a) by (unfold amem_rng, TFB_FRAME6a, BT_FRAME6a in *; lia).
  assert (AF2 : amem_rng SP 112) by (unfold amem_rng, TFB_FRAME6a, BT_FRAME6a in *; lia).
  assert (Ha0 : 0 <= a) by (unfold amem_rng, SHB, HIGHMEM_LO in Ha; lia).
  destruct (sh_pre a n y Ha0 Hn Hy) as (x & Hx & <-).
  destruct Hin as [H|Hin]; [exact (shadow_apart a n SP 112 x Ha AF2 Hx H)|].
  unfold GC in Hin. cbn [in_franges] in Hin. destruct Hin as [H|[H|[H|[H|[]]]]].
  - exact (shadow_apart a n S dsl_SIZE x Ha AS Hx H).
  - exact (shadow_apart a n PB PBL x Ha AP Hx H).
  - exact (shadow_apart a n _ _ x Ha AF1 Hx H).
  - exact (shadow_apart a n TM 4 x Ha AT Hx H).
Qed.

Lemma gall_noimg : forall x, in_franges GALL x -> ~ (IMG6A_LO <= x < IMG6A_HI).
Proof.
  intros x [Hx|Hx]; [|exact (gfb_noimg x Hx)].
  pose proof tf_sp_hi as (SH1 & SH2). unfold IMG6A_LO, IMG6A_HI, TFB_FRAME6a, BT_FRAME6a, HIGHMEM_LO in *. lia.
Qed.

(* every FI memory agrees with the entry memory outside GALL, and grows from it *)
Lemma fi_all : forall m1 m X, FI m1 m X -> agree_out GALL mem m /\ mem_grows mem m.
Proof.
  intros m1 m X (_ & _ & HAG & _ & HG & HP & HG1 & _). split.
  - eapply agree_out_trans; [eapply agree_out_weaken; [exact HP|] | eapply agree_out_weaken; [exact HAG | exact gfb_gall]].
    intros x [H|[]]. left. exact H.
  - eapply mem_grows_trans; [exact HG1 | exact HG].
Qed.

(* the entry facts every FI memory keeps *)
Section Keep.
Variables (m1 m : word -> option byte) (X : deflate_state).
Hypothesis HF : FI m1 m X.
Let HAG : agree_out GALL mem m := proj1 (fi_all m1 m X HF).
Let HG : mem_grows mem m := proj2 (fi_all m1 m X HF).

Lemma fi_shzS : shz0 s6a_segs m S dsl_SIZE.
Proof.
  apply (shz0_agree s6a_segs GALL mem m S dsl_SIZE HAG); [|exact (tfa_shzS HH)].
  apply gall_disj_sh; [exact (tfa_amS HH) | unfold dsl_SIZE; lia | exact (tfa_sf HH)].
Qed.

Lemma fi_shzP : shz0 s6a_segs m PB PBL.
Proof.
  apply (shz0_agree s6a_segs GALL mem m PB PBL HAG); [|exact (tfa_shzP HH)].
  apply gall_disj_sh; [exact (tfa_amP HH) | exact (tfa_pbl HH) | exact (tfa_pf HH)].
Qed.

Lemma fi_stk : stk_shz0 s6a_segs m sp TFB_FRAME6a.
Proof.
  unfold stk_shz0 in *.
  apply (shz0_agree s6a_segs GALL mem m _ _ HAG); [|exact (tfa_stk HH)].
  pose proof tf_fake_place as FP. unfold SHB, HIGHMEM_LO in FP. pose proof tf_sp_hi as (SH1 & SH2). pose proof (tfa_sp1 HH) as SP1.
  pose proof ATOP_range as AR. unfold ATOP_MIN, ATOP_MAX in AR.
  apply gall_disj_sh; [exact (tfa_amF HH) | unfold TFB_FRAME6a, BT_FRAME6a; lia|].
  right. unfold TFB_FRAME6a, BT_FRAME6a, AFake_iface.FAKESZ in *. lia.
Qed.

Lemma fi_rt : rt_cellsA m.
Proof. exact (rt_cellsA_agree GALL mem m (tfa_rt HH) HAG gall_noimg). Qed.

Lemma fi_mi : Mem.mem_inv s6a_segs m.
Proof.
  apply (proj1 rom_local6a_mem_inv mem m (tfa_mi HH)).
  intros x Hx. apply HAG. intro Hin. exact (gall_noimg _ Hin Hx).
Qed.

Lemma fi_sb : shbase_ok s6a_segs m.
Proof. exact (proj1 fi_rt). Qed.

Lemma fi_rwS : rwin m S dsl_SIZE.
Proof.
  pose proof (tfa_rwS HH) as (Ha & RLO & RHI & H1 & H2 & H3 & H4 & H4' & H5).
  split; [exact Ha|]. exists RLO, RHI. repeat (split; [assumption|]).
  unfold ShadowWrA.shw in *. eapply Frame.wr_at_transport; [exact H5|]. apply ShadowKitA.wmono_grow. exact HG.
Qed.

Lemma fi_rwP : rwin m PB PBL.
Proof.
  pose proof (tfa_rwP HH) as (Ha & RLO & RHI & H1 & H2 & H3 & H4 & H4' & H5).
  split; [exact Ha|]. exists RLO, RHI. repeat (split; [assumption|]).
  unfold ShadowWrA.shw in *. eapply Frame.wr_at_transport; [exact H5|]. apply ShadowKitA.wmono_grow. exact HG.
Qed.

Lemma fi_stw : stk_shw s6a_segs m sp TFB_FRAME6a.
Proof.
  unfold stk_shw, ShadowWrA.shw in *.
  eapply Frame.wr_at_transport; [exact (tfa_stw HH)|]. apply ShadowKitA.wmono_grow. exact HG.
Qed.

(* the static tables' shadow: in LowMem's shadow, apart from the client ranges and from the fake region's shadow *)
Lemma fi_tab : trees_tab_shz m.
Proof.
  pose proof (tfa_tab HH) as T.
  (* the two bands through AddrA's names (only-parsing literals), so S17's table moves them *)
  assert (K0 : forall P n, AddrA.d__dist_code <= P -> P + n <= AddrA.d_base_dist + 160 -> 0 < n ->
                           shz0 s6a_segs mem P n -> shz0 s6a_segs m P n).
  { intros P n H1 H2 Hn H. apply (shz0_agree s6a_segs GALL mem m P n HAG); [|exact H].
    apply gall_disj_sh; [unfold amem_rng, SHB; lia | lia |].
    pose proof tf_fake_place as FP. unfold SHB, HIGHMEM_LO in FP. lia. }
  assert (K1 : forall P n, AddrA.d__dist_code <= P -> P + n <= AddrA.d_base_dist + 160 -> 0 < n ->
                           shz s6a_segs mem P n -> shz s6a_segs m P n).
  { intros P n H1 H2 Hn H. apply (shz_agree s6a_segs GALL mem m P n ltac:(lia) Hn HAG); [|exact H].
    apply gall_disj_sh; [unfold amem_rng, SHB; lia | lia |].
    pose proof tf_fake_place as FP. unfold SHB, HIGHMEM_LO in FP. lia. }
  assert (K2 : forall P n, AddrA.d_static_l_desc <= P -> P + n <= AddrA.d_static_bl_desc + 64 -> 0 < n ->
                           shz0 s6a_segs mem P n -> shz0 s6a_segs m P n).
  { intros P n H1 H2 Hn H. apply (shz0_agree s6a_segs GALL mem m P n HAG); [|exact H].
    apply gall_disj_sh; [unfold amem_rng, SHB; lia | lia |].
    pose proof tf_fake_place as FP. unfold SHB, HIGHMEM_LO in FP. lia. }
  destruct T as (T1 & T2 & T3 & T4 & T5 & T6 & T7 & T8 & T9 & T10 & T11 & T12 & T13).
  unfold trees_tab_shz.
  split; [apply K0; [lia | lia | lia | exact T1]|]. split; [apply K0; [lia | lia | lia | exact T2]|].
  split; [apply K0; [lia | lia | lia | exact T3]|]. split; [apply K0; [lia | lia | lia | exact T4]|].
  split; [apply K1; [lia | lia | lia | exact T5]|]. split; [apply K0; [lia | lia | lia | exact T6]|].
  split; [apply K1; [lia | lia | lia | exact T7]|]. split; [apply K0; [lia | lia | lia | exact T8]|].
  split; [apply K1; [lia | lia | lia | exact T9]|]. split; [apply K1; [lia | lia | lia | exact T10]|].
  split; [apply K2; [lia | lia | lia | exact T11]|]. split; [apply K2; [lia | lia | lia | exact T12]|].
  apply K2; [lia | lia | lia | exact T13].
Qed.

(* strm->data_type's shadow byte: apart from the fake region, GALL misses it; inside a live fake frame (r10), it is
   the live blocks' footprint, which FI keeps outside GK *)
Lemma fi_shzT : shz0 s6a_segs m TM 4.
Proof.
  pose proof HSTRM as (_ & _ & _ & _ & _ & A1 & A2 & A3 & SZ & AM).
  pose proof (tfa_tf HH) as TF. unfold FakeOkA.fake_okA in TF. cbn [fst snd] in TF.
  destruct TF as [Hap|[Hap|(c & A & n & HIn & _ & _ & _ & _ & T1 & T2)]].
  - apply (shz0_agree s6a_segs GALL mem m TM 4 HAG); [|exact SZ].
    apply gall_disj_sh; [exact AM | lia | left; exact Hap].
  - apply (shz0_agree s6a_segs GALL mem m TM 4 HAG); [|exact SZ].
    apply gall_disj_sh; [exact AM | lia | right; exact Hap].
  - pose proof HF as (_ & _ & _ & _ & _ & _ & _ & HK).
    assert (Ha0 : 0 <= TM) by (unfold amem_rng, SHB, HIGHMEM_LO in AM; lia).
    assert (HB : 0 <= shadow_of TM /\ shadow_of TM + Z.of_nat (nshz TM 4) <= 2 ^ 64).
    { unfold amem_rng, SHB, HIGHMEM_LO in AM. unfold shadow_of, nshz, SHB.
      rewrite !Z.shiftr_div_pow2 by lia. rewrite Z2Nat.id by (Z.div_mod_to_equations; lia).
      Z.div_mod_to_equations. lia. }
    apply (shz0_agree s6a_segs (BtKeepA.rng_out (shadow_of TM) (Z.of_nat (nshz TM 4))) mem m TM 4);
      [| apply BtKeepA.rng_out_disj | exact SZ].
    apply (BtKeepA.fk_out_rng GK LB mem m _ _ HK); [lia | lia |].
    intros y Hy. split; [exact (gk_disj_sh TM 4 AM ltac:(lia) y Hy)|].
    destruct (sh_pre TM 4 y Ha0 ltac:(lia) Hy) as (x & Hx & <-).
    right. exists x. split; [exists c, A, n; split; [exact HIn | lia] | reflexivity].
Qed.

End Keep.

(* FI across a step whose writes stay in GFB and which keeps the live blocks outside GC (build_tree) *)
Lemma fi_stepK : forall m1 m m' X X',
  FI m1 m X -> BRm m' X' -> trees_rod_clearA m' -> agree_out GFB m m' -> mem_grows m m' ->
  FrameA.fk_keep_out GC LB m m' -> FI m1 m' X'.
Proof.
  intros m1 m m' X X' (_ & _ & HAG & MF & HG & HP & HG1 & HK) HB HRC HAG' HG' HK'.
  split; [exact HB|]. split; [exact HRC|].
  split; [eapply agree_out_trans; [exact HAG | exact HAG']|].
  split; [intros x Hx; apply HG'; apply MF; exact Hx|].
  split; [eapply mem_grows_trans; [exact HG | exact HG']|]. split; [exact HP|]. split; [exact HG1|].
  apply (BtKeepA.fk_out_trans GK LB mem m m' HK).
  apply (BtKeepA.fk_out_weaken GC GK LB m m' HK'). intros x Hx. unfold GK. cbn [in_franges]. right. exact Hx.
Qed.

(* FI across a step whose writes stay in GC *)
Lemma fi_step : forall m1 m m' X X',
  FI m1 m X -> BRm m' X' -> trees_rod_clearA m' -> agree_out GC m m' -> mem_grows m m' -> FI m1 m' X'.
Proof.
  intros m1 m m' X X' HF HB HRC HAG' HG'. apply (fi_stepK m1 m m' X X' HF HB HRC); [| exact HG' |].
  - eapply agree_out_weaken; [exact HAG' | exact gc_gfb].
  - exact (BtKeepA.fk_out_of_agree GC LB m m' HAG').
Qed.

Lemma fi_init : forall m1 X, BRm m1 X -> trees_rod_clearA m1 -> mapped m1 (sp - TFB_FRAME6a) TFB_FRAME6a ->
  agree_out [(SP, 112)] mem m1 -> mem_grows mem m1 -> FI m1 m1 X.
Proof.
  intros m1 X HB HRC MF HP HG. split; [exact HB|]. split; [exact HRC|]. split; [apply agree_out_refl|].
  split; [exact MF|]. split; [apply mem_grows_refl|]. split; [exact HP|]. split; [exact HG|].
  apply (BtKeepA.fk_out_weaken [(SP, 112)] GK LB mem m1 (BtKeepA.fk_out_of_agree _ LB _ _ HP)).
  intros x [Hx|[]]. unfold GK. cbn [in_franges]. left. exact Hx.
Qed.

(* the post's keep (r10): every FI memory keeps the live blocks outside WT *)
Lemma fi_keepT : forall m1 m X, FI m1 m X -> FrameA.fk_keep_out WT LB mem m.
Proof.
  intros m1 m X (_ & _ & _ & _ & _ & _ & _ & HK). apply (BtKeepA.fk_out_weaken GK WT LB mem m HK).
  intros x Hx. unfold GK, GC, WT in *. cbn [in_franges] in *. unfold TFB_FRAME6a, BT_FRAME6a in *. lia.
Qed.

(* the frame's own cells across a stretch inside FI *)
Lemma fi_frame : forall m1 m X a w v, FI m1 m X -> cell s6a_segs m1 a w v -> SP <= a -> a + Z.of_nat w <= sp ->
  cell s6a_segs m a w v.
Proof.
  intros m1 m X a w v (_ & _ & HAG & _) Hc H1 H2. pose proof tf_sp_hi as (SH1 & SH2).
  apply (cell_agree_out s6a_segs GFB m1 m a w v HAG); [| unfold TFB_FRAME6a, BT_FRAME6a, HIGHMEM_LO in *; lia | lia | exact Hc].
  intros x Hx. apply frame_gfb. lia.
Qed.

(* GC's ranges are client ranges for the heap predicate (FrameHeapA.aheap_frame_a) *)
Lemma gc_client : forall (CI : list (Z * Z)) r, In r GC -> AMalloc_iface.aclient_range CI LB (ATOP + 4096) (fst r) (snd r).
Proof.
  intros CI r Hr. pose proof tf_sp_hi as (SH1 & SH2). pose proof (tfa_sp1 HH) as SP1.
  unfold GC in Hr. destruct Hr as [<-|[<-|[<-|[<-|[]]]]]; cbn [fst snd].
  - destruct (tfa_lS HH) as (b & Hb & H1 & H2). exact (BtA_26.acr_block CI LB b S dsl_SIZE Hb H1 H2).
  - destruct (tfa_lP HH) as (b & Hb & H1 & H2). exact (BtA_26.acr_block CI LB b PB PBL Hb H1 H2).
  - apply BtA_26.acr_stack; unfold TFB_FRAME6a, BT_FRAME6a in *; lia.
  - destruct (tfa_lT HH) as (b & Hb & H1 & H2). exact (BtA_26.acr_block CI LB b TM 4 Hb H1 ltac:(lia)).
Qed.

Lemma own_client : forall (CI : list (Z * Z)), AMalloc_iface.aclient_range CI LB (ATOP + 4096) SP 112.
Proof.
  intros CI. pose proof tf_sp_hi as (SH1 & SH2). pose proof (tfa_sp1 HH) as SP1.
  apply BtA_26.acr_stack; unfold TFB_FRAME6a, BT_FRAME6a in *; lia.
Qed.

End Walk.
End FXG.
