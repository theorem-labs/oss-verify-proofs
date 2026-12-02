(*                           (                       ; planner               's written             ;           ): C5 DUA
   relabel of the UNREPLAYED 11-15 ASan text       D17b/D6A/BtA_28.v by port_r4 (          ) + retarget_r5 (      AddrA ->
   r2 AddrA, qualifier AddrA). RETARGET notes: HRI as the image range `rng RNG AddrA.img_lo (AddrA.img_hi - AddrA.img_lo)`
   (the form BtA_23.bt_walkA takes). Otherwise the 11-15 statements with module paths renamed only.
   SPEED (    ; its first r2 build: file 193 s u, 8 sentences over 2.0 s u): eight sentences ran tauto / lia over the whole
   context, where `unfold amem_rng .. in *` makes every amem_rng fact a disjunction:
   - the two `tauto` steps (membership in appended frame lists, 7.6 / 10.6 s u) are now `clear - Hx; tauto`;
   - in path_fakeA, the side goals of HDW, HSAV4's Ho, HFC4 and the frame shadow's two cases (lia 11.6 / 11.6 / 4.4 / 51.7 /
     62.6 s u), and FKE's `amem_rng` flag conjunct (2.3 s u), now start with `clear -` of all but the range facts they use.
   These are the only speed edits. *)
(*            (shared C5               , rules               ):                          ,                 11-15 text                   (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* reloc14 8e80c3e6455b5fb8ace7e3a69f86caeb *)
(*         (ASan trees.c,          ): build_tree on the dsl ASan image, part 28: the fake frame's path,
   +0x74 .. the return (the walk, the epilogue, the slot flag, fake_release_a), the whole call (bt_mainA), and
   its proof of TreesApiF6a r8's build_tree_run6aF (build_tree_run6aF_ok). F4 (r8): the live blocks' keep, as every
   write off the state is the stack, the fresh frame, its shadow or its slot flag (BtKeepA). NEW. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import
  SymEx2Expr SymEx2 SymEx2Tac MemRel DSLayout BitsLib BuildTreeLib TreesRod MemFill.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import ZIface DeflateState Trees TreeModel SendModel GenBitlenModel
  CompressModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Mem Frame Step CellBridge Cells.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require ABase. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require AFake_iface. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require AMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import LayoutA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import RTlsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowWrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require DAImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require ShadowKitA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import DKBase6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import TreesApi6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import TrApi6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import RtCellsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Callee6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import CalleeF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import CalleeFk6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import DeflKitA6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import TreesRod6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import TrInitApi6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import FrameA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import BtFrameFk6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import TreesRodA6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import TreesApiF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import ShadowE1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import ShadowSym.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require FrameHeapA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require BtA_1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require BtA_10. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require BtA_18. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require BtA_20. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require BtA_23. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require BtA_24. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require BtA_25.
Import ListNotations.
Local Open Scope Z_scope.
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.

From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require BtA_26. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require BtA_27. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require BtKeepA.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.
Context {rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.RunConst.runConstT}.

Local Abbreviation FKBa c F := (ABase.mkABlock (ABase.ABFake c) F (AFake_iface.fk_fsize c)).
Local Abbreviation cell1_byte := BtA_26.cell1_byte.
Local Abbreviation wr_at_mapped := BtA_26.wr_at_mapped.
Local Abbreviation agree_app_l := BtA_26.agree_app_l.

Section Asm.
Variable AHEAPa : ABase.alayout -> footprint -> AsanCtrl.astate -> list ABase.ablock -> (word -> option byte) -> Prop.
Variable CI : list (Z * Z).
Hypothesis HFH : FrameHeapA.aheap_frame_a AHEAPa CI.

Local Abbreviation heap_keep := (BtA_26.heap_keep AHEAPa CI HFH).
Local Abbreviation acr_stack := (BtA_26.acr_stack CI).
Local Abbreviation acr_stack_sh := (BtA_26.acr_stack_sh CI).
Local Abbreviation acr_block := (BtA_26.acr_block CI).
Local Abbreviation acr_fake_sh := (BtA_26.acr_fake_sh CI).

(* ---------------- the call's context: TreesApiF6a r8's build_tree_run6aF premises ---------------------- *)
Section Main.
Variables (RNG : footprint) (L : ABase.alayout) (st : AsanCtrl.astate) (LB : list ABase.ablock)
          (F : franges) (mem0 mem : word -> option byte) (S : Z) (p : ds_ptrs) (PBL : Z)
          (ds : deflate_state) (ra : word) (sp : Z) (t : tree_id) (regs : bvmap 5 word).
Local Abbreviation PB := (p_pending_buf p).
Hypothesis HSM : stack_malloc_run6aPFk AHEAPa 1.
Hypothesis HFR : fake_release_a AHEAPa.
Hypothesis HAM : asan_memset_run6aFk.
Hypothesis HLb : BRH F S p PBL.
Hypothesis HFS : sub_franges F S dsl_SIZE.
Hypothesis Hret : ret_ok ra.
Hypothesis HS8 : S mod 8 = 0.
Hypothesis HBR : BR6a F mem0 S p PBL mem ds.
Hypothesis HRC : trees_rod_clearA mem.
Hypothesis HSAFE : GenBitlenModel.bt_safe ds t.
Hypothesis Hcf : call_frame F mem S PB PBL sp BT_FRAME6a.
Hypothesis P10 : getr regs 10 = zw S.
Hypothesis P11 : getr regs 11 = zw (S + dsc_off t).
Hypothesis P2 : getr regs 2 = zw sp.
Hypothesis P1 : getr regs 1 = ra.
Hypothesis HAH : AHEAPa L RNG st LB mem.
Hypothesis HFK : forall x, in_franges (fake_out L) x -> in_franges F x.
Hypothesis HSF : S + dsl_SIZE <= ABase.al_fake L \/ ABase.al_fake L + AFake_iface.FAKESZ <= S.
Hypothesis HPF : PB + PBL <= ABase.al_fake L \/ ABase.al_fake L + AFake_iface.FAKESZ <= PB.
Hypothesis P4 : getr regs 4 = zw RATP_A.
Hypothesis HLIVE : exists b, In b LB /\ ABase.ab_addr b <= S /\ S + dsl_SIZE <= ABase.ab_addr b + ABase.ab_size b.
Hypothesis HRT : rt_cellsA mem.
Hypothesis HMI : Mem.mem_inv s6a_segs mem.
Hypothesis HSB : shbase_ok s6a_segs mem.
Hypothesis HSZ : shz0 s6a_segs mem S dsl_SIZE.
Hypothesis HAS : amem_rng S dsl_SIZE.
Hypothesis HRW : rwin mem S dsl_SIZE.
Hypothesis HTT : trees_tab_shz mem.
Hypothesis HSK : stk_shz0 s6a_segs mem sp BT_FRAME6a.
Hypothesis HSW : stk_shw s6a_segs mem sp BT_FRAME6a.
Hypothesis HIMG : forall x, in_franges F x -> ~ (IMG6A_LO <= x < IMG6A_HI).
Hypothesis HSP1 : ATOP + 4096 + BT_FRAME6a <= sp.
Hypothesis HSP2 : sp <= ABase.al_top L.
Hypothesis HRI : rng RNG AddrA.img_lo (AddrA.img_hi - AddrA.img_lo).
Hypothesis HRF : rng RNG (sp - BT_FRAME6a) BT_FRAME6a.
Hypothesis HRFs : rng RNG (shadow_of (sp - BT_FRAME6a)) (Z.of_nat (nshz (sp - BT_FRAME6a) BT_FRAME6a)).
Hypothesis HRS : rng RNG S dsl_SIZE.
Hypothesis HRSs : rng RNG (shadow_of S) (Z.of_nat (nshz S dsl_SIZE)).
Hypothesis HWS : win_shad_rng RNG S dsl_SIZE.
Hypothesis HAFK : AFake_iface.afake_rng L RNG.
Hypothesis HRTAB : rng RNG TAB_SH_LO (TAB_SH_HI - TAB_SH_LO).
Hypothesis HRDESC : rng RNG DESC_SH_LO (DESC_SH_HI - DESC_SH_LO).
(* r6 *)
Hypothesis HPBA : amem_rng PB PBL.
Hypothesis HAF : amem_rng (sp - BT_FRAME6a) BT_FRAME6a.
Hypothesis HFKB : ABase.ablk (ABase.al_fake L) (ABase.al_fake L + AFake_iface.FAKESZ).
(* r8: every live block in the client windows *)
Hypothesis HLBK : BtKeepA.lb_ablk LB.

(* BtA_26's facts over this Section's context *)
Local Abbreviation sa := (BtA_26.sa sp).
Local Abbreviation EXT := (BtA_26.EXT sp).
Local Abbreviation GC := (BtA_26.GC L sp).
Local Abbreviation CALLCLOB := BtA_26.CALLCLOB.
Local Abbreviation sp_hi := (BtA_26.sp_hi S sp HAS HSP1 HAF).
Local Abbreviation sa_f := (BtA_26.sa_f S sp HAS HSP1 HAF).
Local Abbreviation fake_place := (BtA_26.fake_place L HFKB).
Local Abbreviation al_fake8 := (BtA_26.al_fake8 L S).
Local Abbreviation ext_rng := (BtA_26.ext_rng S sp HAS HSP1 HAF).
Local Abbreviation win_real := (BtA_26.win_real L mem S sp HAS HSK HSP1 HAF HFKB).
Local Abbreviation desc_rng := (BtA_26.desc_rng RNG HRDESC).
Local Abbreviation tab_rng := (BtA_26.tab_rng RNG HRTAB).
Local Abbreviation walk_ctx := (BtA_26.walk_ctx RNG L F mem0 mem S p PBL ds ra sp HLb HFS Hret HS8 HBR HRC Hcf HFK
  HSF HPF HSZ HAS HSP1 HRI HRF HRFs HRS HRSs HPBA HAF HFKB).
Local Abbreviation walk_pre := (BtA_26.walk_pre L F mem S p PBL sp t Hcf HRT HMI HAS HRW HTT HSP1 HAF HFKB).
Local Abbreviation call_phase := (BtA_26.call_phase AHEAPa CI HFH RNG L st LB F mem S p PBL ra sp t regs HSM HLb Hcf
  P10 P11 P2 P1 HAH P4 HRT HMI HAS HSK HSP1 HSP2 HRI HRF HAFK HAF HFKB).

Local Abbreviation path_realA := (BtA_27.path_realA AHEAPa CI HFH RNG L st LB F mem0 mem S p PBL ds ra sp t regs
  HAM HLb HFS Hret HS8 HBR HRC HSAFE Hcf P2 P1 HFK HSF HPF HLIVE HRT HMI HSZ HAS HRW HTT HSK HSW HIMG HSP1 HRI HRF
  HRFs HRS HRSs HWS HRTAB HRDESC HPBA HAF HFKB HLBK).

Local Abbreviation SHF FBa := (FBa / 2 ^ 3 + 2147450880).

(* the fake frame's slot-flag cell, the last of stack_malloc's five *)
Lemma rw_flag_cell : forall m F0 (j0 j1 j2 fl : word) junk,
  OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.Step.rw_cells s6a_segs m F0
    [Cells.C8 j0; Cells.C8 j1; Cells.C8 j2; Cells.CB (Z.to_nat (AFake_iface.fk_fsize 1 - 32)) junk; Cells.C8 fl] ->
  cell s6a_segs m (F0 + 120) 8 (bv_unsigned fl).
Proof.
  intros m F0 j0 j1 j2 fl junk H. apply CellBridge.cell_ov.
  exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.Step.rw_cells_read s6a_segs m F0 _ 120 (Cells.C8 fl) H eq_refl).
Qed.

(* r8: the fake path's writes off the state are the stack, the fresh frame, its shadow and its slot flag, none of them
   in the live blocks' footprint *)
Lemma keep_fakeA : forall m2 m' Fk,
  Fk mod 64 = 0 -> ABase.ablk Fk (Fk + AFake_iface.fk_fsize 1) ->
  ABase.al_fake L + 4096 <= AFake_iface.fflag L 1 Fk < ABase.al_fake L + 36864 ->
  (forall a, (Fk <= a < Fk + AFake_iface.fk_fsize 1 \/ a = AFake_iface.fflag L 1 Fk) -> ~ ABase.in_block LB a) ->
  agree_out (BtA_23.WW S sa Fk sa ++ [(SHF Fk, 16); (Fk, 8); (AFake_iface.fflag L 1 Fk, 1)]) m2 m' ->
  FrameA.fk_keep_out [(sp - 288, 288)] LB mem m2 -> FrameA.fk_keep_out [(S, dsl_SIZE)] LB mem m'.
Proof.
  intros m2 m' Fk HF64 HFab HFLR HNB HAGW HKO2. pose proof sp_hi as (SH1 & SH2). pose proof sa_f as (SA1 & SA2).
  pose proof ATOP_range as AR. unfold ATOP_MIN, ATOP_MAX in AR.
  assert (FS1 : AFake_iface.fk_fsize 1 = 128) by reflexivity. rewrite FS1 in HFab, HNB.
  apply (BtKeepA.fk_out_trans _ LB _ m2 _).
  - apply (BtKeepA.fk_out_shrink _ _ LB _ _ HKO2). intros x _ Hin _. cbn [in_franges] in Hin.
    apply BtKeepA.not_lbkeep_hi; [exact HLBK | unfold BT_FRAME6a, HIGHMEM_LO in *; lia].
  - apply (BtKeepA.fk_out_agree _ LB _ m2 m' HAGW). intros x _ Hin NW.
    rewrite !BtA_25.in_franges_app in Hin. unfold BtA_23.WW, Callee6a.AM_STK in Hin.
    cbn [in_franges] in Hin, NW. change (2 ^ 3) with 8 in Hin.
    destruct Hin as [[H|[H|[H|[H|[H|[]]]]]]|[H|[H|[H|[]]]]];
      [exfalso; apply NW; left; exact H | | | | | | |];
      first [ apply BtKeepA.not_lbkeep_hi; [exact HLBK | unfold BT_FRAME6a, HIGHMEM_LO in *; lia]
            | apply (BtKeepA.not_lbkeep_win LB Fk (Fk + 128) x HLBK HFab); [lia | apply HNB; left; lia]
            | apply (BtKeepA.not_lbkeep_win_shadow LB Fk 128 x HLBK HFab);
                [Z.div_mod_to_equations; lia | lia | intros a Ha; apply HNB; left; exact Ha
                | rewrite shadow_of_div; change (2 ^ 3) with 8; change (128 / 8) with 16; lia]
            | apply (BtKeepA.not_lbkeep_win LB _ _ x HLBK HFKB);
                [unfold AFake_iface.FAKESZ; lia | apply HNB; right; lia] ].
Qed.

(* ---------------- the fake frame: +0x74 .. the return ---------------- *)
Lemma path_fakeA : forall R1 m2 Fk,
  mstepsF s6a_segs RNG (mkst regs (zw A6A_BUILD_TREE) mem s6a_rom)
          (mkst R1 ((waddr! (AddrA.f_build_tree + 0x74)) : word) m2 s6a_rom) ->
  getr R1 10 = zw Fk -> getr R1 2 = zw sa -> getr R1 8 = zw sp -> getr R1 9 = zw sa ->
  getr R1 18 = zw (S + dsc_off t) -> getr R1 19 = zw S -> getr R1 26 = zw 2147450880 ->
  (forall r : reg, reg_in r CALLCLOB = false -> getr R1 r = getr regs r) ->
  BtA_20.SAV sp m2 regs -> agree_out GC mem m2 -> mem_grows mem m2 ->
  stk_shz0 s6a_segs m2 sa SM_STK ->
  0 < Fk -> Fk mod 64 = 0 -> ABase.ablk Fk (Fk + AFake_iface.fk_fsize 1) ->
  AHEAPa L RNG st (FKBa 1 Fk :: LB) m2 ->
  shw s6a_segs m2 Fk (AFake_iface.fk_fsize 1) ->
  (exists (j0 j1 j2 : word) (junk : list byte),
     OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.Step.rw_cells s6a_segs m2 Fk
       [Cells.C8 j0; Cells.C8 j1; Cells.C8 j2; Cells.CB (Z.to_nat (AFake_iface.fk_fsize 1 - 32)) junk;
        Cells.C8 (Z_to_bv 64 (AFake_iface.fflag L 1 Fk))]) ->
  ABase.al_fake L + 36864 <= Fk -> Fk + AFake_iface.fk_fsize 1 <= ABase.al_fake L + AFake_iface.FAKESZ ->
  ABase.al_fake L + 4096 <= AFake_iface.fflag L 1 Fk < ABase.al_fake L + 36864 ->
  Mem.wr_at s6a_segs m2 (AFake_iface.fflag L 1 Fk) 1 ->
  (forall a, (Fk <= a < Fk + AFake_iface.fk_fsize 1 \/ a = AFake_iface.fflag L 1 Fk) -> ~ ABase.in_block LB a) ->
  FrameA.fk_keep_out [(sp - 288, 288)] LB mem m2 ->
  exists R m',
    mstepsF s6a_segs RNG (mkst regs (zw A6A_BUILD_TREE) mem s6a_rom) (mkst R ra m' s6a_rom)
    /\ BR6a F mem0 S p PBL m' (build_tree ds t)
    /\ trees_rod_clearA m' /\ AHEAPa L RNG st LB m'
    /\ FrameA.fk_keep_out [(S, dsl_SIZE)] LB mem m'
    /\ stk_shz0 s6a_segs m' sp BT_FRAME6a
    /\ getr R 2 = getr regs 2
    /\ (forall r : reg, reg_in r BT_CLOB6a = false -> getr R r = getr regs r).
Proof.
  intros R1 m2 Fk Hms01 G10 G2 G8 G9 G18 G19 G26 Hfr01 HSAV2 HAG2 HGR2 HSK2 HF0 HF64 HFab HAH2 HSW2 HRWC
         HPL1 HPL2 HFLR HWF HNB HKO2.
  set (fl := AFake_iface.fflag L 1 Fk) in *.
  pose proof sp_hi as (SH1 & SH2). pose proof sa_f as (SA1 & SA2). pose proof fake_place as FP.
  assert (SPB : 17594333495296 + 4608 <= sp) by (clear - SH1; unfold HIGHMEM_LO, BT_FRAME6a in SH1; lia).
  pose proof al_fake8 as AF8.
  pose proof Hcf as (Hsp' & HFf & MF0 & HfS & HfP).
  pose proof HLb as (HS' & HPB' & HDSP & _).
  pose proof ATOP_range as AR. unfold ATOP_MIN, ATOP_MAX in AR.
  pose proof HAFK as (RFK & RFKs & _).
  assert (FS1 : AFake_iface.fk_fsize 1 = 128) by reflexivity.
  rewrite FS1 in HFab, HPL2, HSW2.
  assert (HFK1 : forall a n, ABase.al_fake L <= a -> a + n <= ABase.al_fake L + AFake_iface.FAKESZ ->
                   sub_franges (F ++ EXT) a n).
  { intros a n H1 H2 x Hx. apply BtA_25.in_franges_app_l. apply HFK. unfold fake_out. cbn [in_franges]. left. lia. }
  assert (HFKs : forall a n, shadow_of (ABase.al_fake L) <= a ->
                   a + n <= shadow_of (ABase.al_fake L) + AFake_iface.FAKESZ / 8 -> sub_franges (F ++ EXT) a n).
  { intros a n H1 H2 x Hx. apply BtA_25.in_franges_app_l. apply HFK. unfold fake_out. cbn [in_franges]. right. left. lia. }
  (* ---- the selection: the fake frame ---- *)
  destruct (BtA_24.sel_fakeA m2 RNG R1 Fk G10 ltac:(unfold ABase.ablk, ABase.KLS in HFab; lia))
    as (R2 & Hms2 & G15 & G25 & Hfr2).
  assert (HAG03 : agree_out (GC ++ [(sa - 4096, 8)]) mem m2) by (apply agree_app_l; exact HAG2).
  pose proof (walk_ctx m2 HAG03 HGR2) as HH.
  destruct (walk_pre m2 HAG03 HGR2) as (HSD3 & HST3 & HEX3 & HRT3 & HMI3 & HRW3).
  assert (HDW : disj_franges (BtA_23.W0 S sa Fk) (shadow_of (sa - Callee6a.AM_STK))
                  (Z.of_nat (nshz (sa - Callee6a.AM_STK) Callee6a.AM_STK))).
  { intros x Hx Hin. unfold BtA_23.W0, Callee6a.AM_STK in *. cbn [in_franges] in Hin.
    rewrite shadow_of_div in Hx. unfold nshz in Hx. rewrite !Z.shiftr_div_pow2 in Hx by (unfold BT_FRAME6a, HIGHMEM_LO in *; lia).
    rewrite Z2Nat.id in Hx by (unfold BT_FRAME6a, HIGHMEM_LO in *; Z.div_mod_to_equations; lia).
    unfold ABase.ablk, ABase.AIMG_HI, ABase.KLS, amem_rng, SHB, BT_FRAME6a, HIGHMEM_LO, dsl_SIZE in *.
    change (2 ^ 3) with 8 in *.
    clear - Hx Hin SH1 SH2 SA1 SA2 FP HSP1 HAS AR HFab HPL1 HPL2; Z.div_mod_to_equations; lia. }
  assert (HFB0 : BtA_18.FBF (F ++ EXT) S p PBL sa RNG Fk).
  { unfold BtA_18.FBF. unfold ABase.ablk, ABase.AIMG_HI, ABase.KLS in HFab.
    split; [Z.div_mod_to_equations; lia|]. split; [unfold HIGHMEM_LO in *; lia|].
    split; [unfold amem_rng, SHB, HIGHMEM_LO in *; lia|].
    split; [unfold BtA_1.apz, dsl_SIZE, AFake_iface.FAKESZ in *; lia|].
    split; [unfold BtA_1.apz, AFake_iface.FAKESZ in *; lia|].
    split; [unfold BtA_1.apz, BT_FRAME6a in *; lia|].
    split; [unfold BtA_1.apz, amem_rng, SHB, HIGHMEM_LO, dsl_SIZE in *; Z.div_mod_to_equations; lia|].
    split; [unfold BtA_1.apz, amem_rng, SHB, HIGHMEM_LO in *; Z.div_mod_to_equations; lia|].
    split; [apply HFK1; unfold AFake_iface.FAKESZ in *; lia|].
    split; [apply HFKs; rewrite !shadow_of_div; unfold AFake_iface.FAKESZ in *; change (2 ^ 3) with 8;
            Z.div_mod_to_equations; lia|].
    split; [eapply rng_sub; [exact RFK | lia | lia]|].
    eapply rng_sub; [exact RFKs | unfold AsanEmbed.shad, AsanEmbed.ASHOFF; rewrite Z.shiftr_div_pow2 by lia;
                                  change (2 ^ 3) with 8; Z.div_mod_to_equations; lia|].
    unfold AsanEmbed.shad, AsanEmbed.shlen, AsanEmbed.ASHOFF, AFake_iface.FAKESZ in *.
    rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia. }
  destruct HRWC as (j0 & j1 & j2 & junk & HRWC).
  assert (HFM2 : BtA_18.FBM m2 Fk).
  { pose proof HRWC as (_ & HW). split.
    - intros x Hx. apply (wr_at_mapped m2 Fk 128); [exact HW | unfold ABase.ablk, ABase.AIMG_HI in HFab; lia
                                                    | unfold ABase.ablk, ABase.KLS in HFab; lia | lia].
    - intros x Hx. apply (wr_at_mapped m2 (shadow_of Fk) (Z.of_nat (nshz Fk 128))); [exact HSW2 | | |].
      + rewrite shadow_of_div. unfold ABase.ablk in HFab. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia.
      + rewrite shadow_of_div. unfold nshz. rewrite !Z.shiftr_div_pow2 by lia.
        rewrite Z2Nat.id by (Z.div_mod_to_equations; lia). unfold ABase.ablk, ABase.KLS in HFab.
        change (2 ^ 3) with 8. Z.div_mod_to_equations. lia.
      + rewrite shadow_of_div. unfold nshz. rewrite !Z.shiftr_div_pow2 by lia.
        rewrite Z2Nat.id by (Z.div_mod_to_equations; lia). change (2 ^ 3) with 8 in *. Z.div_mod_to_equations. lia. }
  assert (HIMG' : forall x, in_franges (F ++ EXT) x -> ~ (IMG6A_LO <= x < IMG6A_HI)).
  { intros x Hx. apply BtA_25.in_franges_app in Hx. destruct Hx as [Hx|Hx]; [exact (HIMG x Hx)|].
    pose proof (ext_rng x Hx) as (_ & E2). unfold IMG6A_LO, IMG6A_HI. lia. }
  (* ---- the walk ---- *)
  assert (WA1 : sp - BT_FRAME6a <= sa - Callee6a.AM_STK) by (unfold Callee6a.AM_STK, BT_FRAME6a; lia).
  assert (WA2 : sa <= sa) by lia.
  assert (WA3 : HIGHMEM_LO <= sp - BT_FRAME6a) by exact SH1.
  destruct (BtA_23.bt_walkA (F ++ EXT) mem0 m2 S p PBL ds ra sp sa t RNG HH HAM HIMG' R2 Fk Fk sa HSAFE
              HSD3 HST3 HEX3 HRT3 HMI3 HRW3 HWS HSK2 HDW WA1 WA2 WA3 HFB0 HFM2 HRI desc_rng tab_rng
              G25 G15 ltac:(rewrite (Hfr2 9%bv eq_refl); exact G9) ltac:(rewrite (Hfr2 18%bv eq_refl); exact G18)
              ltac:(rewrite (Hfr2 19%bv eq_refl); exact G19) ltac:(rewrite (Hfr2 26%bv eq_refl); exact G26)
              ltac:(rewrite (Hfr2 2%bv eq_refl); exact G2) ltac:(unfold ABase.ablk, ABase.KLS in HFab; lia))
    as (R3 & m4 & mc & Hms3 & HCIN & HLG & HFM4 & HGCB & HWW & HSK4 & Hfr3).
  pose proof (BtA_23.grows_of RNG _ _ _ _ _ _ Hms3) as G24.
  (* ---- the saved registers and the slot flag's cell survive the walk ---- *)
  assert (HSAV4 : BtA_20.SAV sp m4 regs).
  { destruct HSAV2 as (V1 & V8 & V9 & V18 & V19 & V20 & V21 & V22 & V23 & V24 & V25 & V26 & V27).
    assert (Ho : forall a v, sp - 104 <= a -> a + 8 <= sp -> cell s6a_segs m2 a 8 v -> cell s6a_segs m4 a 8 v).
    { intros a v Ha1 Ha2 Hc.
      apply (cell_agree_out s6a_segs _ m2 m4 a 8 v HWW); [| lia | cbn; lia | exact Hc].
      intros x Hx Hin. unfold BtA_23.WW, Callee6a.AM_STK in Hin. cbn [in_franges] in Hin.
      unfold ABase.ablk, ABase.KLS, amem_rng, SHB, BT_FRAME6a, HIGHMEM_LO, dsl_SIZE in *. change (2 ^ 3) with 8 in Hin.
      clear - Hx Hin Ha1 Ha2 SH1 SH2 SA1 SA2 FP HSP1 HfS AR HFab HPL1 HPL2; Z.div_mod_to_equations; lia. }
    unfold BtA_20.SAV. repeat split; (apply Ho; [lia | lia | assumption]). }
  assert (HFC4 : cell s6a_segs m4 (Fk + 120) 8 fl).
  { pose proof (rw_flag_cell m2 Fk j0 j1 j2 _ junk HRWC) as C.
    change (Z_to_bv 64 fl) with (zw fl) in C. rewrite u_zw_small in C by (unfold AFake_iface.FAKESZ, ABase.ablk, ABase.KLS in *; lia).
    apply (cell_agree_out s6a_segs _ m2 m4 (Fk + 120) 8 fl HWW); [| lia | cbn; lia | exact C].
    intros x Hx Hin. unfold BtA_23.WW, Callee6a.AM_STK in Hin. cbn [in_franges] in Hin.
    unfold ABase.ablk, ABase.KLS, amem_rng, SHB, BT_FRAME6a, HIGHMEM_LO, dsl_SIZE, AFake_iface.FAKESZ in *.
    change (2 ^ 3) with 8 in Hin.
    clear - Hx Hin SH1 SH2 SA1 SA2 FP HSP1 HSF HAS AR HFab HPL1 HPL2; Z.div_mod_to_equations; lia. }
  assert (HFKE : BtA_20.FKE (F ++ EXT) S p PBL sp RNG m4 Fk fl).
  { unfold BtA_20.FKE. unfold ABase.ablk, ABase.AIMG_HI, ABase.KLS in HFab. pose proof HFM4 as (_ & MS4).
    split; [unfold amem_rng, SHB, HIGHMEM_LO in *; lia|].
    split; [eapply rng_sub; [exact RFK | lia | lia]|].
    split; [unfold BtA_1.apz, BT_FRAME6a in *; lia|].
    split; [unfold BtA_1.apz, amem_rng, SHB, HIGHMEM_LO in *; Z.div_mod_to_equations; lia|].
    split; [apply HFKs; rewrite !shadow_of_div; unfold AFake_iface.FAKESZ in *; change (2 ^ 3) with 8;
            Z.div_mod_to_equations; lia|].
    split; [eapply rng_sub; [exact RFKs | unfold AsanEmbed.shad, AsanEmbed.ASHOFF; rewrite Z.shiftr_div_pow2 by lia;
                                         change (2 ^ 3) with 8; Z.div_mod_to_equations; lia|];
            unfold AsanEmbed.shad, AsanEmbed.shlen, AsanEmbed.ASHOFF, AFake_iface.FAKESZ in *;
            rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia|].
    split.
    { intros x Hx. apply G24. apply (wr_at_mapped m2 (shadow_of Fk) (Z.of_nat (nshz Fk 128))); [exact HSW2 | | |].
      - rewrite shadow_of_div. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia.
      - rewrite shadow_of_div. unfold nshz. rewrite !Z.shiftr_div_pow2 by lia.
        rewrite Z2Nat.id by (Z.div_mod_to_equations; lia). change (2 ^ 3) with 8. Z.div_mod_to_equations. lia.
      - rewrite shadow_of_div. unfold nshz. rewrite !Z.shiftr_div_pow2 by lia.
        rewrite Z2Nat.id by (Z.div_mod_to_equations; lia). change (2 ^ 3) with 8 in *. Z.div_mod_to_equations. lia. }
    split; [exact HFC4|].
    split; [unfold amem_rng, SHB, HIGHMEM_LO, AFake_iface.FAKESZ in *;
            clear - HFLR FP AR; lia|].
    split; [unfold AFake_iface.FAKESZ in *; lia|].
    split; [apply HFK1; unfold AFake_iface.FAKESZ in *; lia|].
    split; [eapply rng_sub; [exact RFK | lia | unfold AFake_iface.FAKESZ in *; lia]|].
    split; [intros x Hx; apply G24; apply (wr_at_mapped m2 fl 1 HWF); [unfold AFake_iface.FAKESZ in *; lia | lia | exact Hx]|].
    split; [unfold BtA_1.apz, dsl_SIZE, AFake_iface.FAKESZ in *; lia|].
    split; [unfold BtA_1.apz, AFake_iface.FAKESZ in *; lia|].
    split; [unfold BtA_1.apz, BT_FRAME6a, AFake_iface.FAKESZ in *; lia|].
    unfold BtA_1.apz. lia. }
  pose proof HGCB as (C7 & C6 & C13 & C14 & C18 & C26 & C9 & C27).
  assert (C8 : getr R3 8 = zw sp) by (rewrite (Hfr3 8%bv eq_refl), (Hfr2 8%bv eq_refl); exact G8).
  (* ---- the epilogue on the fake frame ---- *)
  destruct (BtA_20.ep_fakeA (F ++ EXT) mem0 m2 S p PBL ds ra sp sa t RNG HH R3 regs m4 m4 (build_tree ds t) Fk mc fl
              HCIN HLG HFB0 HFM4 HFKE HSAV4 P1 C6 C27 C9 C8)
    as (R & m' & Hms4 & HB' & HRC' & MF' & HAG4 & HFL & HRES & HR1 & HfrE).
  assert (HALL : agree_out (GC ++ BtA_23.WW S sa Fk sa ++ [(SHF Fk, 16); (Fk, 8); (fl, 1)]) mem m').
  { eapply BtA_23.ag_step.
    - eapply BtA_23.ag_step; [apply agree_app_l; exact HAG2 | exact HWW |].
      intros x Hx. (try rewrite !BtA_25.in_franges_app in Hx); rewrite !BtA_25.in_franges_app. clear - Hx; tauto.
    - exact HAG4.
    - intros x Hx. (try rewrite !BtA_25.in_franges_app in Hx); rewrite !BtA_25.in_franges_app. clear - Hx; tauto. }
  assert (HSKF : stk_shz0 s6a_segs m' sp BT_FRAME6a).
  { unfold stk_shz0. apply BtA_25.shz0_of_bytes; [unfold BT_FRAME6a, HIGHMEM_LO in *; lia | lia | unfold BT_FRAME6a; lia |].
    intros x Hx. rewrite shadow_of_div in Hx. unfold nshz in Hx.
    rewrite !Z.shiftr_div_pow2 in Hx by (unfold BT_FRAME6a, HIGHMEM_LO in *; lia).
    rewrite Z2Nat.id in Hx by (unfold BT_FRAME6a, HIGHMEM_LO in *; Z.div_mod_to_equations; lia).
    change (2 ^ 3) with 8 in Hx.
    destruct (Z_lt_dec (bv_unsigned x) ((sa - 4096) / 8 + 2147450880)) as [A1|A1];
      [|destruct (Z_lt_dec (bv_unsigned x) (sa / 8 + 2147450880)) as [A2|A2]].
    - rewrite (HALL x).
      + apply (BtA_25.shz0_bytes mem (sp - BT_FRAME6a) BT_FRAME6a); [unfold BT_FRAME6a, HIGHMEM_LO in *; lia | lia
                                                                 | unfold BT_FRAME6a; lia | exact HSK |].
        rewrite shadow_of_div. unfold nshz. rewrite !Z.shiftr_div_pow2 by (unfold BT_FRAME6a, HIGHMEM_LO in *; lia).
        rewrite Z2Nat.id by (unfold BT_FRAME6a, HIGHMEM_LO in *; Z.div_mod_to_equations; lia).
        change (2 ^ 3) with 8. lia.
      + unfold GC, fake_out, stk_out, SM_STK, BtA_23.WW, Callee6a.AM_STK.
        rewrite !BtA_25.in_franges_app. cbn [in_franges]. rewrite !shadow_of_div. unfold nshz.
        rewrite !Z.shiftr_div_pow2 by (unfold BT_FRAME6a, HIGHMEM_LO in *; lia).
        unfold ABase.ablk, ABase.KLS, amem_rng, SHB, AFake_iface.FAKESZ, BT_FRAME6a, HIGHMEM_LO, dsl_SIZE in *.
        change (2 ^ 3) with 8.
        clear - Hx A1 SH1 SH2 SA1 SA2 FP HSP1 HAS AR HFab HPL1 HPL2 HFLR; Z.div_mod_to_equations; lia.
    - rewrite (HAG4 x).
      + apply (BtA_25.shz0_bytes m4 (sa - Callee6a.AM_STK) Callee6a.AM_STK);
          [unfold Callee6a.AM_STK, BT_FRAME6a, HIGHMEM_LO in *; lia | unfold Callee6a.AM_STK; lia
          | unfold Callee6a.AM_STK; lia | exact HSK4 |].
        rewrite shadow_of_div. unfold nshz, Callee6a.AM_STK.
        rewrite !Z.shiftr_div_pow2 by (unfold BT_FRAME6a, HIGHMEM_LO in *; lia).
        rewrite Z2Nat.id by (unfold BT_FRAME6a, HIGHMEM_LO in *; Z.div_mod_to_equations; lia).
        change (2 ^ 3) with 8. Z.div_mod_to_equations. lia.
      + cbn [in_franges]. unfold ABase.ablk, ABase.KLS, AFake_iface.FAKESZ, BT_FRAME6a, HIGHMEM_LO in *.
        change (2 ^ 3) with 8. Z.div_mod_to_equations. lia.
    - rewrite (HALL x).
      + apply (BtA_25.shz0_bytes mem (sp - BT_FRAME6a) BT_FRAME6a); [unfold BT_FRAME6a, HIGHMEM_LO in *; lia | lia
                                                                 | unfold BT_FRAME6a; lia | exact HSK |].
        rewrite shadow_of_div. unfold nshz. rewrite !Z.shiftr_div_pow2 by (unfold BT_FRAME6a, HIGHMEM_LO in *; lia).
        rewrite Z2Nat.id by (unfold BT_FRAME6a, HIGHMEM_LO in *; Z.div_mod_to_equations; lia).
        change (2 ^ 3) with 8. lia.
      + unfold GC, fake_out, stk_out, SM_STK, BtA_23.WW, Callee6a.AM_STK.
        rewrite !BtA_25.in_franges_app. cbn [in_franges]. rewrite !shadow_of_div. unfold nshz.
        rewrite !Z.shiftr_div_pow2 by (unfold BT_FRAME6a, HIGHMEM_LO in *; lia).
        unfold ABase.ablk, ABase.KLS, amem_rng, SHB, AFake_iface.FAKESZ, BT_FRAME6a, HIGHMEM_LO, dsl_SIZE in *.
        change (2 ^ 3) with 8.
        clear - Hx A1 A2 SH1 SH2 SA1 SA2 FP HSP1 HAS AR HFab HPL1 HPL2 HFLR; Z.div_mod_to_equations; lia. }
  exists R, m'.
  split.
  { eapply mstepsF_trans; [exact Hms01|]. eapply mstepsF_trans; [exact Hms2|].
    eapply mstepsF_trans; [exact Hms3 | exact Hms4]. }
  split.
  { apply (BtA_25.BR_narrow F EXT mem0 S p PBL m' (build_tree ds t) HB').
    intros x Hx HnF. pose proof (ext_rng _ Hx) as (E1 & E2).
    assert (HX : shadow_of (sp - BT_FRAME6a) <= bv_unsigned x
                 < shadow_of (sp - BT_FRAME6a) + Z.of_nat (nshz (sp - BT_FRAME6a) BT_FRAME6a))
      by (unfold EXT in Hx; cbn [in_franges] in Hx; lia).
    rewrite (BtA_25.shz0_bytes m' (sp - BT_FRAME6a) BT_FRAME6a ltac:(unfold BT_FRAME6a, HIGHMEM_LO in *; lia)
               ltac:(lia) ltac:(unfold BT_FRAME6a; lia) HSKF x HX).
    rewrite <- (BtA_25.shz0_bytes mem (sp - BT_FRAME6a) BT_FRAME6a ltac:(unfold BT_FRAME6a, HIGHMEM_LO in *; lia)
               ltac:(lia) ltac:(unfold BT_FRAME6a; lia) HSK x HX).
    pose proof (BR_out _ _ _ _ _ _ _ _ _ _ _ HBR) as (_ & _ & _ & _ & HAGF & _).
    apply HAGF. exact HnF. }
  split; [exact HRC'|].
  split.
  { assert (HAH4 : AHEAPa L RNG st (FKBa 1 Fk :: LB) m4).
    { apply (heap_keep L RNG st (FKBa 1 Fk :: LB) m2 m4 (BtA_23.WW S sa Fk sa) HAH2 HWW G24).
      intros r Hr. unfold BtA_23.WW, Callee6a.AM_STK in Hr. unfold ABase.ablk, ABase.KLS in HFab.
      destruct Hr as [<-|[<-|[<-|[<-|[<-|[]]]]]]; cbn [fst snd].
      - destruct HLIVE as (b & Hb & Hb1 & Hb2). exact (acr_block (FKBa 1 Fk :: LB) b S dsl_SIZE (or_intror Hb) Hb1 Hb2).
      - apply acr_stack; unfold BT_FRAME6a in *; lia.
      - apply (acr_block (FKBa 1 Fk :: LB) (FKBa 1 Fk) Fk 96 (or_introl eq_refl)); cbn [ABase.ab_addr ABase.ab_size]; rewrite ?FS1; lia.
      - apply (acr_fake_sh (FKBa 1 Fk :: LB) 1 Fk); [left; reflexivity | | rewrite FS1];
          unfold AsanEmbed.ASHOFF; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia.
      - apply acr_stack; unfold BT_FRAME6a, Callee6a.AM_STK in *; lia. }
    apply (HFR L RNG st LB m4 m' 1 Fk HAH4).
    - eapply agree_out_weaken; [exact HAG4|]. intros x Hx. cbn [in_franges] in Hx |- *. rewrite FS1.
      rewrite shadow_of_div. change (128 / 8) with 16. fold fl. lia.
    - exact (BtA_23.grows_of RNG _ _ _ _ _ _ Hms4).
    - fold fl. change (Z_to_bv 64 fl) with (zw fl). apply cell1_byte; [exact HFL | unfold AFake_iface.FAKESZ in *; lia]. }
  split.
  { apply (keep_fakeA m2 m' Fk HF64 HFab HFLR HNB); [|exact HKO2].
    eapply BtA_23.ag_step; [apply agree_app_l; exact HWW | exact HAG4 |].
    intros x Hx. apply BtA_25.in_franges_app. right. exact Hx. }
  split; [exact HSKF|].
  destruct HRES as (W2 & W8 & W9 & W18 & W19 & W20 & W21 & W22 & W23 & W24 & W25 & W26 & W27).
  split; [rewrite W2, P2; reflexivity|].
  apply (frame_fix R regs 2%bv); [rewrite W2, P2; reflexivity|].
  apply (frame_fix R regs 8%bv); [exact W8|]. apply (frame_fix R regs 9%bv); [exact W9|].
  apply (frame_fix R regs 18%bv); [exact W18|]. apply (frame_fix R regs 19%bv); [exact W19|].
  apply (frame_fix R regs 20%bv); [exact W20|]. apply (frame_fix R regs 21%bv); [exact W21|].
  apply (frame_fix R regs 22%bv); [exact W22|]. apply (frame_fix R regs 23%bv); [exact W23|].
  apply (frame_fix R regs 24%bv); [exact W24|]. apply (frame_fix R regs 25%bv); [exact W25|].
  apply (frame_fix R regs 26%bv); [exact W26|]. apply (frame_fix R regs 27%bv); [exact W27|].
  intros r Hr.
  rewrite (HfrE r) by (eapply reg_in_sub; [|exact Hr]; reflexivity).
  rewrite (Hfr3 r) by (eapply reg_in_sub; [|exact Hr]; reflexivity).
  rewrite (Hfr2 r) by (eapply reg_in_sub; [|exact Hr]; reflexivity).
  apply Hfr01. eapply reg_in_sub; [|exact Hr]; reflexivity.
Qed.

(* ---------------- the whole call ---------------- *)
Lemma bt_mainA :
  exists R m',
    mstepsF s6a_segs RNG (mkst regs (zw A6A_BUILD_TREE) mem s6a_rom) (mkst R ra m' s6a_rom)
    /\ BR6a F mem0 S p PBL m' (build_tree ds t)
    /\ trees_rod_clearA m' /\ AHEAPa L RNG st LB m'
    /\ FrameA.fk_keep_out [(S, dsl_SIZE)] LB mem m'
    /\ stk_shz0 s6a_segs m' sp BT_FRAME6a
    /\ getr R 2 = getr regs 2
    /\ (forall r : reg, reg_in r BT_CLOB6a = false -> getr R r = getr regs r).
Proof.
  destruct call_phase as (R1 & m2 & Fk & Hms01 & G10 & G2 & G8 & G9 & G18 & G19 & G26 & Hfr01 & HSAV2 & HAG2 & HGR2
                          & HSK2 & HMI2 & HKO2 & HCASE).
  destruct HCASE as [(-> & HAH2) | (HF0 & HF64 & HFab & HAH2 & _ & HSW2 & HRWC & HPL1 & HPL2 & HFLR & HNB & HWF)].
  - exact (path_realA R1 m2 Hms01 G10 G2 G8 G9 G18 G19 G26 Hfr01 HSAV2 HAG2 HGR2 HSK2 HAH2 HKO2).
  - exact (path_fakeA R1 m2 Fk Hms01 G10 G2 G8 G9 G18 G19 G26 Hfr01 HSAV2 HAG2 HGR2 HSK2 HF0 HF64 HFab HAH2 HSW2 HRWC
             HPL1 HPL2 HFLR HWF HNB HKO2).
Qed.

End Main.

(* TreesApiF6a r8's build_tree_run6aF. The heap predicate's frame rule is the Section hypothesis HFH (         
          /       ). *)
Theorem build_tree_run6aF_ok : TreesApiF6a.build_tree_run6aF AHEAPa GenBitlenModel.bt_safe.
Proof. unfold TreesApiF6a.build_tree_run6aF. intros. apply bt_mainA; assumption. Qed.
End Asm.
End FXG.
