(*            (shared C5               , rules               ):                          ,                 11-15 text                   (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* reloc14 78073761b2745254e48f86b775f6e175 *)
(*         (ASan trees.c,          ): build_tree on the dsl ASan image, part 11: gen_bitlen's
   __asan_memset(&bl_count, 0, 32) (+0xff0) through CalleeFk6a's asan_memset_run6aFk (a Section hypothesis), the way
   unit-d's InitBlk6a ib_tailA takes its own call: the call is the 32 zero bytes at &bl_count, and the memory is
   unchanged outside memset's stack window. NEW. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Mem.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import
  SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux DSLayout FillWinMem TreeMem BitsModel BitsModel2 MemFill
  RomRead TreesRod BitsLib BuildTreeLib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import
  ZIface DeflateState Trees LmatchModel FillWinModel TreeModel SendModel TreesTab BuildTreeModel GenBitlenModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import LayoutA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import StackA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import ShadowE1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import ShadowSym. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import TreesApi6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import TreesRod6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import TreesRodA6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import BtA_1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import BtTac6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require RtCellsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Callee6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require CalleeF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require CalleeFk6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require DeflKitA6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require DeflKitF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require DKBase6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6U Require BuildTree6u_1.
Import ListNotations.
Local Open Scope Z_scope.
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Local Ltac symex_read_hook ::= bt_read_hook.
Local Ltac symexF_acc_hook0 ::= bt_acc_hook.
Unset Lia Cache. Unset Nia Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

Section Walk.
Variables (F : franges) (mem0 mem : word -> option byte).
Variables (S : Z) (p : ds_ptrs) (PBL : Z) (ds : deflate_state) (ra : word) (sp sa : Z).
Variable (t : tree_id).
Variable (RNG : footprint).
Local Abbreviation PB := (p_pending_buf p).
Local Abbreviation U := (bt_upd ds t).
Local Abbreviation BRm := (BR6a F mem0 S p PBL).

Hypothesis HH : BTHa F mem0 mem S p PBL ds ra sp sa RNG.

Let HLb : BRH F S p PBL := bta_L _ _ _ _ _ _ _ _ _ _ _ HH.
Let HFS : sub_franges F S dsl_SIZE := bta_FS _ _ _ _ _ _ _ _ _ _ _ HH.
Let Hcf : call_frame F mem S PB PBL sp BT_FRAME6a := bta_fr _ _ _ _ _ _ _ _ _ _ _ HH.
Let HAS : amem_rng S dsl_SIZE := bta_amS _ _ _ _ _ _ _ _ _ _ _ HH.
Let HAF : amem_rng (sp - BT_FRAME6a) BT_FRAME6a := bta_amF _ _ _ _ _ _ _ _ _ _ _ HH.
Let Hsa : sa mod 32 = 0 /\ sp - 320 <= sa <= sp - 288 := bta_sa _ _ _ _ _ _ _ _ _ _ _ HH.
Let HRS : rng RNG S dsl_SIZE := bta_rS _ _ _ _ _ _ _ _ _ _ _ HH.
Let HRF : rng RNG (sp - BT_FRAME6a) BT_FRAME6a := bta_rF _ _ _ _ _ _ _ _ _ _ _ HH.
Let HRI : rng RNG AddrA.img_lo (AddrA.img_hi - AddrA.img_lo) := bta_rI _ _ _ _ _ _ _ _ _ _ _ HH.

Local Abbreviation CI := (BtA_1.CI F mem0 S p PBL sp).

(* BR across a change inside F that misses the state and the pending buffer (unit-d's InitBlk6a BR_winA) *)
Lemma BR_win : forall m m' s G,
  BRm m s -> agree_out G m m' -> (forall x, in_franges G x -> in_franges F x) ->
  disj_franges G S dsl_SIZE -> disj_franges G PB PBL -> (forall x, m x <> None -> m' x <> None) -> BRm m' s.
Proof.
  intros m m' s G (A & B & C & D & E & H & I & J & K) Hag HGF HdS HdP Hgr.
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

Section Memset.
Hypothesis AMEMSET : CalleeFk6a.asan_memset_run6aFk.

(* __asan_memset(&bl_count, 0, 32) from its entry to the return at +0xff4, with the stack pointer SPC of the call
   (sa on the fake-frame path, sa - 96 on the real one): bl_count is zeroed; the memory is unchanged outside the
   state and memset's stack window, whose shadow stays zero *)
Lemma gm_callA : forall regs m FC DL HP HL HM DP BC OL SL MC SPC,
  CI m m (U FC DL HP HL HM DP BC OL SL MC) -> shz0 s6a_segs m S dsl_SIZE -> arr_len BC = 16 ->
  RtCellsA.rt_cellsA m -> Mem.mem_inv s6a_segs m -> DeflKitA6a.rwin m S dsl_SIZE ->
  StackA.stk_shz0 s6a_segs m SPC Callee6a.AM_STK ->
  sp - BT_FRAME6a <= SPC - Callee6a.AM_STK -> SPC <= sa -> HIGHMEM_LO <= sp - BT_FRAME6a ->
  CalleeF6a.win_shad_rng RNG S dsl_SIZE ->
  getr regs 10 = zw (S + 2976) -> getr regs 11 = zw 0 -> getr regs 12 = zw 32 ->
  getr regs 1 = zw (addr! (AddrA.f_build_tree + 0xff4)) -> getr regs 2 = zw SPC ->
  exists R M',
    mstepsF s6a_segs RNG (mkst regs ((waddr! AddrA.f___asan_memset) : word) m s6a_rom)
            (mkst R ((waddr! (AddrA.f_build_tree + 0xff4)) : word) M' s6a_rom)
    /\ CI M' M' (U FC DL HP HL HM DP (arr_fill BC 0 16 0) OL SL MC) /\ shz0 s6a_segs M' S dsl_SIZE
    /\ agree_out [(S, dsl_SIZE); (SPC - Callee6a.AM_STK, Callee6a.AM_STK)] m M'
    /\ StackA.stk_shz0 s6a_segs M' SPC Callee6a.AM_STK
    /\ getr R 2 = zw SPC
    /\ (forall r : reg, reg_in r Callee6a.asan_mem_clob = false -> getr R r = getr regs r).
Proof.
  intros regs m FC DL HP HL HM DP BC OL SL MC SPC HC HZ LBC HRT HMI HRWS HSTK HS1 HS2 HHI HWSR P10 P11 P12 P1 P2.
  pose proof HLb as HL'. destruct HL' as (HS' & HPB & HD & _). unfold dsl_SIZE in HS', HD.
  destruct HC as (HB & HRC & _ & MF). unfold mapped, BT_FRAME6a in MF.
  destruct (BR_out _ _ _ _ _ _ _ _ _ _ _ HB) as (_ & _ & _ & _ & _ & MS & MP & HGR). unfold mapped, dsl_SIZE in MS.
  pose proof Hcf as (Hsp' & HFf & _ & HfS & HfP). unfold BT_FRAME6a, dsl_SIZE in Hsp', HFf, HfS, HfP.
  pose proof Hsa as Hsa'. pose proof HAF as HAF'. pose proof HAS as HAS'.
  unfold amem_rng, SHB, HIGHMEM_LO, BT_FRAME6a, dsl_SIZE in HAF', HAS'.
  unfold Callee6a.AM_STK, BT_FRAME6a, HIGHMEM_LO in HS1, HHI.
  assert (BF : sp <= 2 ^ 47) by lia.
  assert (BS : 0 <= S /\ S + 5968 <= 2 ^ 47) by lia.
  (* the call's premises *)
  assert (SHZ : shz s6a_segs m (S + 2976) 32).
  { apply shz0_shz; [lia | lia |].
    apply (DeflKitA6a.shz0_sub m S dsl_SIZE (S + 2976) 32 HZ); unfold dsl_SIZE; lia. }
  assert (WIN : Callee6a.asan_win m (S + 2976) 32).
  { apply (DeflKitA6a.asan_win_rwin m S dsl_SIZE); [exact HRWS | unfold dsl_SIZE; lia..]. }
  assert (MAPK : mapped m (SPC - Callee6a.AM_STK) Callee6a.AM_STK).
  { intros x Hx. apply MF. unfold Callee6a.AM_STK in Hx. lia. }
  destruct (AMEMSET RNG m regs (S + 2976) 0 32 (zw (addr! (AddrA.f_build_tree + 0xff4))) SPC
              ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(intros x Hx; apply MS; lia) ltac:(intros _; split; assumption)
              HRT HMI ltac:(unfold Callee6a.AM_STK, HIGHMEM_LO; lia) ltac:(lia) HSTK MAPK
              ltac:(unfold Callee6a.AM_STK; lia) ltac:(apply ret_ok_even; reflexivity) P1 P2 P10 P11 P12
              HRI ltac:(eapply rng_sub; [exact HRF | unfold BT_FRAME6a, Callee6a.AM_STK; lia | unfold BT_FRAME6a, Callee6a.AM_STK; lia])
              ltac:(eapply rng_sub; [exact HRS | unfold dsl_SIZE; lia | unfold dsl_SIZE; lia])
              ltac:(intros _; eapply DeflKitF6a.wsr_subK; [exact HWSR | lia | lia | unfold dsl_SIZE; lia]))
    as (R1 & M1 & Hms1 & R10 & R2 & Hfr1 & Hfill & HagM & HSTK1 & HGR1 & HMI1).
  (* memset as the 32 zero bytes at &bl_count *)
  set (M0 := wbytes m (zw (S + 2976)) (repeat (ms_bb 0) 32)).
  assert (M0L : forall x, M0 x = if (S + 2976 <=? bv_unsigned x) && (bv_unsigned x <? S + 3008) then Some (ms_bb 0) else m x).
  { intros x. subst M0. rewrite wbytes_const_lookup by (cbn; lia).
    replace (S + 2976 + Z.of_nat 32) with (S + 3008) by (cbn; lia). reflexivity. }
  assert (AGT : agree_out (StackA.stk_out SPC Callee6a.AM_STK) M0 M1).
  { intros x Hx. rewrite M0L.
    destruct (Z.leb_spec (S + 2976) (bv_unsigned x)), (Z.ltb_spec (bv_unsigned x) (S + 3008)); cbn [andb].
    - apply Hfill. lia.
    - apply HagM. intros [Hq|Hq]; [cbn in Hq; lia | exact (Hx Hq)].
    - apply HagM. intros [Hq|Hq]; [cbn in Hq; lia | exact (Hx Hq)].
    - apply HagM. intros [Hq|Hq]; [cbn in Hq; lia | exact (Hx Hq)]. }
  assert (AGT0 : agree_out [(S + 2976, 32)] m M0).
  { intros x Hx. rewrite M0L.
    destruct (Z.leb_spec (S + 2976) (bv_unsigned x)), (Z.ltb_spec (bv_unsigned x) (S + 3008)); cbn [andb];
      [exfalso; apply Hx; left; lia | reflexivity..]. }
  assert (STKT : StackA.stk_shz0 s6a_segs M0 SPC Callee6a.AM_STK).
  { eapply (stk_shz0_agree s6a_segs [(S + 2976, 32)] m M0); [exact AGT0 | | exact HSTK].
    apply DeflKitA6a.nogap_apart_shadow; [intros x [H|[]]; unfold SHB, HIGHMEM_LO; cbn in H; lia | unfold Callee6a.AM_STK; lia..]. }
  pose proof (DeflKitA6a.stk_out_tighten M0 M1 SPC Callee6a.AM_STK AGT STKT HSTK1
                ltac:(unfold Callee6a.AM_STK; lia) ltac:(unfold Callee6a.AM_STK; lia) ltac:(lia)) as AGW.
  assert (HB0 : BRm M0 (U FC DL HP HL HM DP (arr_fill BC 0 16 0) OL SL MC)).
  { apply (BRT_blc_fill _ _ _ _ F mem0 S p PBL HLb HFS ds t m M0 FC DL HP HL HM DP BC OL SL MC HB LBC).
    - intros x Hx. rewrite M0L.
      destruct (Z.leb_spec (S + 2976) (bv_unsigned x)), (Z.ltb_spec (bv_unsigned x) (S + 3008)); cbn [andb];
        [reflexivity | lia..].
    - intros x Hx. rewrite M0L.
      destruct (Z.leb_spec (S + 2976) (bv_unsigned x)), (Z.ltb_spec (bv_unsigned x) (S + 3008)); cbn [andb];
        [lia | reflexivity..].
    - intros x Hx. subst M0. apply wbytes_grows. exact Hx. }
  assert (HB1 : BRm M1 (U FC DL HP HL HM DP (arr_fill BC 0 16 0) OL SL MC)).
  { apply (BR_win M0 M1 _ [(SPC - Callee6a.AM_STK, Callee6a.AM_STK)] HB0 AGW).
    - intros x [H|[]]. apply HFf. unfold Callee6a.AM_STK in H. cbn in H. lia.
    - apply disj_franges_cons; [unfold Callee6a.AM_STK, dsl_SIZE; lia | apply disj_franges_nil].
    - apply disj_franges_cons; [unfold Callee6a.AM_STK; lia | apply disj_franges_nil].
    - intros x Hx. rewrite M0L in Hx.
      destruct (Z.leb_spec (S + 2976) (bv_unsigned x)), (Z.ltb_spec (bv_unsigned x) (S + 3008)); cbn [andb] in Hx;
        [rewrite (Hfill x) by lia; discriminate | apply HGR1; exact Hx..]. }
  (* the two changed ranges, from m *)
  assert (AGA : agree_out [(S, dsl_SIZE); (SPC - Callee6a.AM_STK, Callee6a.AM_STK)] m M1).
  { apply (agree_out_trans _ m M0 M1).
    - eapply agree_out_weaken; [exact AGT0|]. intros x [H|[]]. left. cbn in H. unfold dsl_SIZE. lia.
    - eapply agree_out_weaken; [exact AGW|]. intros x [H|[]]. right. left. exact H. }
  exists R1, M1. split.
  { assert (EA : ((waddr! AddrA.f___asan_memset) : word) = zw Callee6a.A6A_ASAN_MEMSET) by (apply bv_eq; reflexivity).
    assert (ER : ((waddr! (AddrA.f_build_tree + 0xff4)) : word) = zw (addr! (AddrA.f_build_tree + 0xff4)))
      by (apply bv_eq; reflexivity).
    rewrite EA, ER. exact Hms1. }
  split.
  { split; [exact HB1|]. split.
    - apply (trees_rod_clearA_agree _ m M1 HRC AGA).
      intros x [H|[H|[]]]; [apply MS; cbn in H; unfold dsl_SIZE in H; lia | apply MF; cbn in H; unfold Callee6a.AM_STK in H; lia].
    - split; [apply agree_out_refl|]. intros x Hx. apply HGR1. apply MF. unfold BT_FRAME6a in Hx. lia. }
  split.
  { apply (shz0_agree s6a_segs _ m M1 S dsl_SIZE AGA); [| exact HZ].
    apply shadow_disj_list; [| exact HAS | unfold dsl_SIZE; lia].
    repeat (apply Forall_cons; [cbn [fst snd]; unfold amem_rng, Callee6a.AM_STK, dsl_SIZE, SHB, HIGHMEM_LO; lia|]).
    apply Forall_nil. }
  split; [exact AGA|]. split; [exact HSTK1|]. split; [exact R2 | exact Hfr1].
Qed.

End Memset.
End Walk.
End FXG.
