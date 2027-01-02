(*            (shared C5               , rules                ):                            ,                 11-15 text                             (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* EDITS (         ,                   ,                ):     inflate_table's four static tables by name (4 + 4 literals, l.106-107 / 315-316; retarget REVIEW lines). *)
(* EDITS PIN (         ,                 ; the     's        rule): 2 Section lemma(s) pinned with `Proof using` = the exact Section variables their proofs use (Set Suggest Proof Using      , round zcp6ea): fkin_of_listZ [none], fkin_sh_of_listZ [none]. Closed types unchanged by construction. *)
(* DRAFT of the both twin (b3, seat of             ): NOT BUILT, NOT REVIEWED. Made by                   from the ASan template                   (md5         ) with the patch list                           (1 patches). The zc heap-read premise at the entry (fkin_of_listZ, fkin_sh_of_listZ, HPZ_ofA, HPZ_entryA, HPK_ofZA, HPKH_ofZA) on the both image: the template's text with the 19 token runs by which the laid both twin of its source                    differs from the ASan text (in 2 declarations: HPZ_ofA 4, HPZ_entryA 15), each applied where this text's tokens are the source's, in the laid twin's own words; nothing else changes. *)
(* reloc14 e3ef52aa6917c946f1b9aa195cf205ba *)
(* unit-d            (zc item 6, piece Z6;           item 2): THE zc HEAP-READ PREMISE AT THE ENTRY, the twin of
   g-residue's DUA/Zi/A_infwHPtop (HPI_ofA / HPI_entryA / HPK_ofA / HPKH_ofA) at ZcHpA.HPZ, where the z_stream and the
   output may sit in a live fake frame of the caller's list FK (ZiBackStmtA.in_fake_listA, ZcInfWEA's place form;
   uncompress2's z_stream and 1-byte buf sit in its class-2 fake frame).
   - fkin_of_listZ / fkin_sh_of_listZ: a sub-range of a range in a fake block of FK, and the shadow of such a range, are
     ZcHpA.fkin_lbZ (every byte in a live fake frame of the context's list, or the shadow of one);
   - HPZ_ofA: HPI_ofA with the z_stream's and the output's places `in_blocksA (LB ++ LBL) .. \/ in_fake_listA FK ..`.
     Only ia_fkapartZ's z_stream / output ranges and their shadows change (the fake case is ia_fkapartZ's right
     disjunct), and MFRAMEA0's client ranges (the fake block is a block of the list); the rest is HPI_ofA's proof;
   - HPZ_entryA: HPI_entryA likewise (the tables' shadows from the memory before the entry);
   - HPK_ofZA / HPKH_ofZA: InflA_CallF.hpkA / InflA_CallAh.hpkAH at HPZ, through ZcHpmfA.HP_enIZ / HP_mfSIZ /
     HP_mfSHIZ.
   NEW. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec StoreOk.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2Expr MemRel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Mem Frame Arr.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowWrA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import RTlsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import FrameA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowE1.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require ShadowSym. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Callee6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require GzHeader.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ZRepA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ZtRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require LibRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require ZiRepA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_infwHJRe. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require ZiBackStmtA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require FrameShA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require FrameShAClient. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require FrameFlagA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AFake_iface. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import Callee6ia. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import Callee6iaF. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import ItRec6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflMem6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_ItBra.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require InflHdSA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require InflA_CallF. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require InflA_CallAh.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_infwStmt. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_infwEntry. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_infwX4. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_infwX6. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_infwHPA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_infwHPtop.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc Require ZcHpA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc Require ZcHpmfA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ArmStmtA.   (* LAST *)
Import ListNotations.
Local Open Scope Z_scope.
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Local Unset Lia Cache. Local Unset Nia Cache. Local Unset Nra Cache.

Local Notation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr.
Local Notation ablk3 := (aptrA * Z * Z)%type.
Local Notation FKBo0 F := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ABFake 0) F (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fk_fsize 0)).

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.
Context {rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.runConstT}.

(** a sub-range of a range in a fake block of FK: every byte in a live fake frame of the context's list *)
Lemma fkin_of_listZ : forall v (FK : list OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablock) P n a k, (forall b, In b FK -> In b (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_LB v)) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.ZiBackStmtA.in_fake_listA FK P n -> P <= a -> a + k <= P + n -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc.ZcHpA.fkin_lbZ v a k.
Proof using.
  intros v FK P n a k HFK (c & A & m & Hin & B1 & B2) H1 H2 x Hx. left.
  exists c, A, m. split; [exact (HFK _ Hin)| lia].
Qed.

(** the shadow of a non-empty range in a fake block of FK: every byte the shadow of a byte of the range *)
Lemma fkin_sh_of_listZ : forall v (FK : list OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablock) P n, (forall b, In b FK -> In b (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_LB v)) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.ZiBackStmtA.in_fake_listA FK P n -> 0 <= P -> 0 < n ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc.ZcHpA.fkin_lbZ v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of P) (Z.of_nat (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.nshz P n)).
Proof using.
  intros v FK P n HFK (c & A & k & Hin & B1 & B2) HP Hn x Hx. right.
  rewrite A_infwHPtop.nshz_eqI in Hx by lia. rewrite ShadowSym.shadow_of_div in Hx. change (2 ^ 3) with 8 in Hx.
  destruct (Z_le_gt_dec (8 * (x - 2147450880)) P) as [Hle|Hgt].
  - exists P. split.
    + exists c, A, k. split; [exact (HFK _ Hin)| lia].
    + rewrite ShadowSym.shadow_of_div. change (2 ^ 3) with 8. Z.to_euclidean_division_equations; lia.
  - exists (8 * (x - 2147450880)). split.
    + exists c, A, k. split; [exact (HFK _ Hin)|]. Z.to_euclidean_division_equations; lia.
    + rewrite ShadowSym.shadow_of_div. change (2 ^ 3) with 8. Z.to_euclidean_division_equations; lia.
Qed.

Section ZHPtop.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AMallocIface.
  #[local] Abbreviation AHEAPa := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AHEAP AI).
  (**          's laws: a heap block lies apart from the fake region; the fake blocks' places (A_infwX6.x_hbl) *)
  Hypothesis FHB : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.FrameShA.frame_hb_a AI.
  Hypothesis FFA : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.FrameFlagA.fake_flag_a AI.

  (** ** HPZ at __asan_stack_malloc_0's return memory, at the body's context *)
  Theorem HPZ_ofA : forall (v : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.icvA) (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (st : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.astate)
      (LB LBL : list ablk3) (FK : list OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablock) (m' : word -> option byte) (lo : Z),
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_LB v = FKBo0 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_NF v) :: map OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.to_ablock (LB ++ LBL) ++ FK ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_SCR v = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_infwEntry.fk_scrA (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_L v) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_NF v) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_CSP v = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.fa_ofA (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_sp v) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ictxA v ->
    AHEAPa (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_L v) RNG st (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_LB v) m' ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_infwEntry.infw_fkokA (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_L v) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_NF v) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_fake (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_L v)) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_fake (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_L v) + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.FAKESZ) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_fake (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_L v) mod 8 = 0 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.afake_rng (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_L v) RNG ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_R0 v) 4 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.RTlsA.RATP_A ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.ATOP + 4096 <= lo -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.HIGHMEM_LO <= lo -> lo + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_infwStmt.INFW_STACK_A <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_sp v ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_sp v <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_top (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_L v) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_infwStmt.in_blocksA (LB ++ LBL) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_S v) 7176 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_infwStmt.in_blocksA (LB ++ LBL) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_ZP v) 112 \/ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.ZiBackStmtA.in_fake_listA FK (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_ZP v) 112 ->
    (0 < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_NI v -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_infwStmt.in_blocksA (LB ++ LBL) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_I0 v) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_NI v)) ->
    (0 < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_NO v -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_infwStmt.in_blocksA (LB ++ LBL) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_P0 v) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_NO v)
                    \/ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.ZiBackStmtA.in_fake_listA FK (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_P0 v) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_NO v)) ->
    (0 < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_WN v -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_infwStmt.in_blocksA (LB ++ LBL) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_WB v) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_WN v) \/ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_WB v = 0 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_WN v <= 32768)) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m' AddrAU.d_inflate_table__lbase 62 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m' AddrAU.d_inflate_table__lext 62 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m' AddrAU.d_inflate_table__dbase 64 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m' AddrAU.d_inflate_table__dext 64 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowWrA.stk_shw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_CSP v) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.Callee6ia.ITSTK_a ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc.ZcHpA.HPZ AI v RNG m'.
  Proof using FHB FFA.
    intros v RNG st LB LBL FK m' lo ELB ESCR ECSP C HP FOK FKB F8 FPK R4 LO1 LO2 LO3 SPT BS BZ BI BO BW T1 T2 T3 T4 SW.
    pose proof (InflMem6a.fa_ofA_bounds (ca_sp v)) as ((Fa1 & Fa2) & Fa3).
    pose proof (@ATOP_range rc) as HA. unfold ATOP_MIN, ATOP_MAX in HA.
    pose proof (AMalloc_iface.AI_layout AI (ca_L v) RNG st _ m' HP) as (_ & _ & ATP & _).
    change (2 ^ 47) with 140737488355328 in ATP.
    assert (ECS : IA_CSTK = 16384) by reflexivity.
    unfold A_infwStmt.INFW_STACK_A, IA_SAVE in *.
    destruct FOK as (FO1 & FO2 & FO3 & FO4 & FO5).
    (* zc: FK's blocks are blocks of the context's list *)
    assert (HFK : forall b, In b FK -> In b (ca_LB v)) by (intros b Hb; rewrite ELB; right; apply in_or_app; right; exact Hb).
    rewrite ELB in HP.
    (* the state *)
    pose proof (A_infwHPtop.blk_okA AI FHB FFA (ca_L v) RNG st LB LBL FK m' (ca_NF v) _ _ HP FKB BS) as (AS & DS).
    (* the stack *)
    assert (STK : forall a k, fa_ofA (ca_sp v) - IA_CSTK <= a -> a + k <= ca_sp v -> 0 <= k ->
                  A_infwHPtop.appR a k /\ A_infwHPtop.apartF (ca_L v) a k).
    { intros a k H1 H2 H3. unfold A_infwHPtop.appR, A_infwHPtop.apartF, HIGHMEM_LO, AFake_iface.FAKESZ in *.
      unfold ABase.ablk, ABase.KLS, ABase.AIMG_HI in FKB. split; lia. }
    (* zc: a sub-range of a heap-block object, apart from the fake region *)
    assert (OBJ : forall P n a k, A_infwStmt.in_blocksA (LB ++ LBL) P n -> P <= a -> a + k <= P + n -> 0 <= k ->
                  disj_franges (fake_out (ca_L v)) a k).
    { intros P n a k BP H1 H2 H3.
      destruct (A_infwHPtop.blk_okA AI FHB FFA (ca_L v) RNG st LB LBL FK m' (ca_NF v) _ _ HP FKB BP) as (AP0 & DP0).
      destruct (A_infwHPtop.app_sub (ca_L v) _ _ a k AP0 DP0 H1 H2 H3) as (A1 & A2).
      exact (A_infwHPtop.djf_app (ca_L v) a k FKB A1 A2). }
    (* zc: the shadow of a heap-block object, apart from the fake region *)
    assert (OBJS : forall P n, A_infwStmt.in_blocksA (LB ++ LBL) P n -> 0 < n ->
                   disj_franges (fake_out (ca_L v)) (shadow_of P) (Z.of_nat (nshz P n))).
    { intros P n BP Hn.
      destruct (A_infwHPtop.blk_okA AI FHB FFA (ca_L v) RNG st LB LBL FK m' (ca_NF v) _ _ HP FKB BP) as (AP0 & DP0).
      exact (A_infwHPtop.djf_sh (ca_L v) P n FKB F8 AP0 DP0 Hn). }
    (* zc: a fake-frame object lies above 0 (its block is ablk) *)
    assert (FK0 : forall P n, ZiBackStmtA.in_fake_listA FK P n -> 0 <= P).
    { intros P n (c & A & k & Hin & B1 & B2).
      pose proof (AMalloc_iface.AI_block_bounds AI (ca_L v) RNG st _ m' _ HP
                    (or_intror (in_or_app _ _ _ (or_intror Hin)))) as (BB0 & _).
      cbn [ABase.ab_addr ABase.ab_size] in BB0. unfold ABase.AIMG_HI in BB0. lia. }
    split.
    - (* hctxZ *)
      unfold ZcHpA.hctxZ. split; [|split; [exact FPK|split; [|split; [|split; [|split]]]]].
      + (* itb_cst *)
        rewrite ELB, ECSP. constructor.
        * exact R4.
        * unfold ITSTK_a, ITFR_a, Callee6a.AM_STK. lia.
        * clear -Fa2 SPT. lia.
        * destruct BS as (b & Hb & B1 & B2).
          assert (Hin : In (to_ablock b) (FKBo0 (ca_NF v) :: map to_ablock (LB ++ LBL) ++ FK))
            by (right; apply in_or_app; left; apply in_map; exact Hb).
          pose proof (AMalloc_iface.AI_block_bounds AI (ca_L v) RNG st _ m' _ HP Hin) as (_ & _ & BB).
          destruct b as [[p A] k]. unfold to_ablock, ab3_addr, ab3_size in *.
          cbn [fst snd ABase.ab_addr ABase.ab_size] in *.
          unfold ITSTK_a, ITFR_a, Callee6a.AM_STK. lia.
        * intros b [<-|Hb].
          -- cbn [ABase.ab_addr ABase.ab_size]. unfold AFake_iface.fk_fsize. change (2 ^ (6 + 0)) with 64. exact FO3.
          -- exact (proj1 (A_infwX6.x_hbl AI FFA (ca_L v) RNG st _ m' (ca_NF v) HP FKB b Hb)).
        * exact FKB.
        * destruct BS as (b & Hb & B1 & B2). exists (to_ablock b). split.
          -- right. apply in_or_app. left. apply in_map. exact Hb.
          -- destruct b as [[p A] k]. unfold to_ablock, ab3_addr, ab3_size in *.
             cbn [fst snd ABase.ab_addr ABase.ab_size] in *. lia.
        * unfold A_infwHPtop.apartF in DS. exact DS.
      + (* the scratch ranges cover the fake region but the hbuf frame's flag-pointer word *)
        rewrite ESCR. intros x Hx Hn. unfold fake_out in Hx. unfold A_infwEntry.fk_scrA. cbn [in_franges] in *.
        lia.
      + (* ia_fkapartZ: every range LMEMA reads apart from the fake region and its shadow, or (the z_stream, the
           output and their shadows) inside live fake frames of the list *)
        intros a n Ha.
        destruct (Z_lt_le_dec 0 n) as [Hn|Hn]; [|left; intros x Hx; exfalso; lia].
        destruct Ha as [Ha|[Ha|[Ha|Ha]]].
        * unfold ia_rdn in Ha.
          destruct Ha as [Ha|[Ha|[Ha|[Ha|[Ha|[Ha|[Ha|[Ha|[]]]]]]]]].
          -- (* the image *)
             left. apply A_infwHPtop.djf_app; [exact FKB| |]; unfold A_infwHPtop.appR, A_infwHPtop.apartF, ABase.KLS;
               unfold ABase.ablk, ABase.AIMG_HI in FKB; lia.
          -- (* inflate()'s frame *)
             left. unfold ia_frd in Ha.
             (* zlib 1.4: InflMem6a.ia_frd starts at FA + 8 (1.3.1: FA + 24) *)
             assert (Hr : fa_ofA (ca_sp v) + 8 <= a /\ a + n <= ca_sp v) by (clear -Ha Fa1 Fa2; lia).
             destruct (STK a n ltac:(clear -Hr ECS; lia) (proj2 Hr) ltac:(lia)) as (A1 & A2).
             exact (A_infwHPtop.djf_app (ca_L v) a n FKB A1 A2).
          -- (* the z_stream *)
             destruct BZ as [BZb|BZf]; [left; exact (OBJ _ _ a n BZb ltac:(lia) ltac:(lia) ltac:(lia))|].
             right. split; [unfold ZcHpA.zpp_rngZ; left; lia|].
             exact (fkin_of_listZ v FK _ _ a n HFK BZf ltac:(lia) ltac:(lia)).
          -- left. destruct (A_infwHPtop.app_sub (ca_L v) _ _ a n AS DS ltac:(lia) ltac:(lia) ltac:(lia)) as (A1 & A2).
             exact (A_infwHPtop.djf_app (ca_L v) a n FKB A1 A2).
          -- left. exact (OBJ _ _ a n (BI ltac:(lia)) ltac:(lia) ltac:(lia) ltac:(lia)).
          -- (* the output *)
             destruct (BO ltac:(lia)) as [BOb|BOf]; [left; exact (OBJ _ _ a n BOb ltac:(lia) ltac:(lia) ltac:(lia))|].
             right. split; [unfold ZcHpA.zpp_rngZ; right; left; lia|].
             exact (fkin_of_listZ v FK _ _ a n HFK BOf ltac:(lia) ltac:(lia)).
          -- destruct (BW ltac:(lia)) as [BWb|(EW0 & EW15)].
             ++ left. exact (OBJ _ _ a n BWb ltac:(lia) ltac:(lia) ltac:(lia)).
             ++ (* no window block yet: the window pointer is 0 and its length small (image memory) *)
                left. apply A_infwHPtop.djf_app; [exact FKB| |];
                  unfold A_infwHPtop.appR, A_infwHPtop.apartF, ABase.KLS;
                  unfold ABase.ablk, ABase.AIMG_HI in FKB; lia.
          -- (* the shadows of the four objects, the input, the output, the window and inflate.c's tables *)
             destruct Ha as (P & len & Hin & Hl & -> & ->). unfold ia_shz_rngs in Hin.
             cbn [In] in Hin.
             destruct Hin as [E|[E|[E|[E|[E|[E|[E|[E|[]]]]]]]]]; injection E as <- <-.
             ++ destruct BZ as [BZb|BZf]; [left; exact (OBJS _ _ BZb Hl)|].
                right. split; [unfold ZcHpA.zpp_rngZ; right; right; left; lia|].
                exact (fkin_sh_of_listZ v FK _ _ HFK BZf (FK0 _ _ BZf) Hl).
             ++ left. exact (A_infwHPtop.djf_sh (ca_L v) _ _ FKB F8 AS DS Hl).
             ++ left. exact (OBJS _ _ (BI Hl) Hl).
             ++ destruct (BO Hl) as [BOb|BOf]; [left; exact (OBJS _ _ BOb Hl)|].
                right. split; [unfold ZcHpA.zpp_rngZ; right; right; right; split; [exact Hl| lia]|].
                exact (fkin_sh_of_listZ v FK _ _ HFK BOf (FK0 _ _ BOf) Hl).
             ++ left. destruct (BW Hl) as [BWb|(EW0 & EW15)]; [exact (OBJS _ _ BWb Hl)|].
                apply A_infwHPtop.djf_sh; [exact FKB | exact F8 | | | exact Hl];
                  unfold A_infwHPtop.appR, A_infwHPtop.apartF, ABase.KLS;
                  unfold ABase.ablk, ABase.AIMG_HI in FKB; lia.
             ++ left. apply A_infwHPtop.djf_sh; [exact FKB | exact F8 | | | exact Hl];
                  unfold A_infwHPtop.appR, A_infwHPtop.apartF, IA_LENFIX, ABase.KLS;
                  unfold ABase.ablk, ABase.AIMG_HI in FKB; lia.
             ++ left. apply A_infwHPtop.djf_sh; [exact FKB | exact F8 | | | exact Hl];
                  unfold A_infwHPtop.appR, A_infwHPtop.apartF, IA_DISTFIX, ABase.KLS;
                  unfold ABase.ablk, ABase.AIMG_HI in FKB; lia.
             ++ left. apply A_infwHPtop.djf_sh; [exact FKB | exact F8 | | | exact Hl];
                  unfold A_infwHPtop.appR, A_infwHPtop.apartF, IA_ORDER, ABase.KLS;
                  unfold ABase.ablk, ABase.AIMG_HI in FKB; lia.
        * left. destruct Ha as [H1 H2]. destruct (STK a n ltac:(lia) H2 ltac:(lia)) as (A1 & A2).
          exact (A_infwHPtop.djf_app (ca_L v) a n FKB A1 A2).
        * left. destruct Ha as [-> ->]. rewrite ECSP.
          destruct (STK (fa_ofA (ca_sp v) - IA_CSTK) IA_CSTK ltac:(lia) ltac:(lia) ltac:(lia)) as (A1 & A2).
          exact (A_infwHPtop.djf_app (ca_L v) _ _ FKB A1 A2).
        * left. destruct Ha as [-> ->]. rewrite ECSP.
          destruct (STK (fa_ofA (ca_sp v) - IA_CSTK) IA_CSTK ltac:(lia) ltac:(lia) ltac:(lia)) as (A1 & A2).
          exact (A_infwHPtop.djf_sh (ca_L v) _ _ FKB F8 A1 A2 ltac:(lia)).
      + (* the hbuf frame lies in a fake block of the list *)
        left. intros a' Ha'. rewrite ELB. exists 0, (ca_NF v), (AFake_iface.fk_fsize 0). split; [left; reflexivity|].
        unfold AFake_iface.fk_fsize, IA_NFR in *. change (2 ^ (6 + 0)) with 64. lia.
      + (* every non-empty range MFRAMEA0 lets change is a client range *)
        rewrite ELB. unfold ia_mf_ivls. rewrite ECSP.
        repeat apply Forall_cons; try apply Forall_nil; cbn [fst snd]; intros Hne.
        * (* inflate()'s frame *)
          left. left. change (2 ^ 47) with 140737488355328. lia.
        * (* the hbuf frame's word at NF + 32 *)
          right. left. exists (FKBo0 (ca_NF v)). split; [left; reflexivity|]. cbn [ABase.ab_addr ABase.ab_size].
          unfold AFake_iface.fk_fsize. change (2 ^ (6 + 0)) with 64. lia.
        * (* the callees' stack *)
          left. left. change (2 ^ 47) with 140737488355328. lia.
        * (* its shadow *)
          rewrite <- A_infwHPA.shad_shadow_ofI.
          assert (E : Z.of_nat (nshz (fa_ofA (ca_sp v) - IA_CSTK) IA_CSTK) = 2048).
          { rewrite A_infwHPtop.nshz_eqI by lia. rewrite ECS. Z.to_euclidean_division_equations; lia. }
          rewrite E. replace (AsanEmbed.shad (fa_ofA (ca_sp v) - IA_CSTK) + 2048
                              - AsanEmbed.shad (fa_ofA (ca_sp v) - IA_CSTK)) with 2048 by lia.
          apply FrameShAClient.aclient_range_shadow; [lia | lia | change (2 ^ 47) with 140737488355328; lia].
        * (* the state *)
          right. left. destruct BS as (b & Hb & B1 & B2). exists (to_ablock b). split.
          -- right. apply in_or_app. left. apply in_map. exact Hb.
          -- destruct b as [[p A] k]. unfold to_ablock, ab3_addr, ab3_size in *.
             cbn [fst snd ABase.ab_addr ABase.ab_size] in *. lia.
        * (* the z_stream: a heap block, or (zc) a fake block of FK *)
          right. left. destruct BZ as [(b & Hb & B1 & B2)|(c & A & k & Hin & B1 & B2)].
          -- exists (to_ablock b). split.
             ++ right. apply in_or_app. left. apply in_map. exact Hb.
             ++ destruct b as [[p A] k]. unfold to_ablock, ab3_addr, ab3_size in *.
                cbn [fst snd ABase.ab_addr ABase.ab_size] in *. lia.
          -- exists (ABase.mkABlock (ABase.ABFake c) A k). split.
             ++ right. apply in_or_app. right. exact Hin.
             ++ cbn [ABase.ab_addr ABase.ab_size]. lia.
        * (* the output, when not empty: a heap block, or (zc) a fake block of FK *)
          right. left. destruct (BO ltac:(lia)) as [(b & Hb & B1 & B2)|(c & A & k & Hin & B1 & B2)].
          -- exists (to_ablock b). split.
             ++ right. apply in_or_app. left. apply in_map. exact Hb.
             ++ destruct b as [[p A] k]. unfold to_ablock, ab3_addr, ab3_size in *.
                cbn [fst snd ABase.ab_addr ABase.ab_size] in *. lia.
          -- exists (ABase.mkABlock (ABase.ABFake c) A k). split.
             ++ right. apply in_or_app. right. exact Hin.
             ++ cbn [ABase.ab_addr ABase.ab_size]. lia.
      + (* the scratch ranges lie in the fake region and its shadow *)
        rewrite ESCR. intros x Hx. unfold A_infwEntry.fk_scrA in Hx. unfold fake_out. cbn [in_franges] in *. lia.
    - (* itb_mem *)
      exists st. constructor; [rewrite ELB; exact HP | exact T1 | exact T2 | exact T3 | exact T4 | exact SW].
  Qed.

  (**          's frame laws for HP_enIZ / HP_mfSIZ / HP_mfSHIZ *)
  Hypothesis FSH : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.FrameShA.frame_sh_a AI.
  Hypothesis FBLK : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.FrameShA.frame_blk_a AI.

  (** HPZ at the stack_malloc return memory m', from the memory m before the entry (the tables' shadows there) *)
  Lemma HPZ_entryA : forall (v : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.icvA) (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (st : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.astate)
      (LB LBL : list ablk3) (FK : list OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablock) (m m' : word -> option byte) (lo : Z),
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_LB v = FKBo0 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_NF v) :: map OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.to_ablock (LB ++ LBL) ++ FK ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_SCR v = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_infwEntry.fk_scrA (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_L v) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_NF v) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_CSP v = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.fa_ofA (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_sp v) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ictxA v ->
    AHEAPa (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_L v) RNG st (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_LB v) m' ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_infwEntry.infw_fkokA (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_L v) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_NF v) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_fake (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_L v)) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_fake (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_L v) + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.FAKESZ) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_fake (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_L v) mod 8 = 0 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.afake_rng (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_L v) RNG ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_R0 v) 4 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.RTlsA.RATP_A ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.ATOP + 4096 <= lo -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.HIGHMEM_LO <= lo -> lo + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_infwStmt.INFW_STACK_A <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_sp v ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_sp v <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_top (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_L v) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_infwStmt.in_blocksA (LB ++ LBL) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_S v) 7176 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_infwStmt.in_blocksA (LB ++ LBL) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_ZP v) 112 \/ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.ZiBackStmtA.in_fake_listA FK (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_ZP v) 112 ->
    (0 < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_NI v -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_infwStmt.in_blocksA (LB ++ LBL) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_I0 v) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_NI v)) ->
    (0 < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_NO v -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_infwStmt.in_blocksA (LB ++ LBL) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_P0 v) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_NO v)
                    \/ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.ZiBackStmtA.in_fake_listA FK (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_P0 v) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_NO v)) ->
    (0 < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_WN v -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_infwStmt.in_blocksA (LB ++ LBL) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_WB v) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_WN v) \/ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_WB v = 0 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_WN v <= 32768)) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m AddrAU.d_inflate_table__lbase 62 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m AddrAU.d_inflate_table__lext 62 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m AddrAU.d_inflate_table__dbase 64 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m AddrAU.d_inflate_table__dext 64 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.agree_out ([(OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_sp v - 672, 672)] ++ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FrameA.fake_out (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_L v) ++ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StackA.stk_out (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.fa_ofA (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_sp v)) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FrameA.SM_STK) m m' ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StackA.stk_shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_CSP v) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.IA_CSTK ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc.ZcHpA.HPZ AI v RNG m'.
  Proof using FHB FFA.
    intros v RNG st LB LBL FK m m' lo ELB ESCR ECSP C HP FOK FKB F8 FPK R4 LO1 LO2 LO3 SPT BS BZ BI BO BW T1 T2 T3 T4 AG
      SZ.
    pose proof (InflMem6a.fa_ofA_bounds (ca_sp v)) as ((Fa1 & Fa2) & Fa3).
    unfold A_infwStmt.INFW_STACK_A, IA_SAVE in *.
    pose proof (AMalloc_iface.AI_layout AI (ca_L v) RNG st _ m' HP) as (_ & _ & ATP & _).
    change (2 ^ 47) with 140737488355328 in ATP.
    assert (HS : ATOP + 4096 <= ca_sp v - 672 - 31 - 4096) by lia.
    apply (HPZ_ofA v RNG st LB LBL FK m' lo ELB ESCR ECSP C HP FOK FKB F8 FPK R4 LO1 LO2
             ltac:(unfold A_infwStmt.INFW_STACK_A; lia) SPT BS BZ BI BO BW).
    - exact (shz_agree s6a_segs _ m m' AddrAU.d_inflate_table__lbase 62 ltac:(lia) ltac:(lia) AG
               (A_infwHPtop.tab_entry_apartA (ca_L v) (ca_sp v) AddrAU.d_inflate_table__lbase 62 FKB HS ltac:(lia) ltac:(lia) ltac:(lia)) T1).
    - exact (shz_agree s6a_segs _ m m' AddrAU.d_inflate_table__lext 62 ltac:(lia) ltac:(lia) AG
               (A_infwHPtop.tab_entry_apartA (ca_L v) (ca_sp v) AddrAU.d_inflate_table__lext 62 FKB HS ltac:(lia) ltac:(lia) ltac:(lia)) T2).
    - exact (shz0_agree s6a_segs _ m m' AddrAU.d_inflate_table__dbase 64 AG
               (A_infwHPtop.tab_entry_apartA (ca_L v) (ca_sp v) AddrAU.d_inflate_table__dbase 64 FKB HS ltac:(lia) ltac:(lia) ltac:(lia)) T3).
    - exact (shz0_agree s6a_segs _ m m' AddrAU.d_inflate_table__dext 64 AG
               (A_infwHPtop.tab_entry_apartA (ca_L v) (ca_sp v) AddrAU.d_inflate_table__dext 64 FKB HS ltac:(lia) ltac:(lia) ltac:(lia)) T4).
    - rewrite ECSP in SZ |- *. apply A_infwHPtop.stk_shw_ofA; [exact SZ | | |]; unfold IA_CSTK, HIGHMEM_LO in *;
        Z.to_euclidean_division_equations; lia.
  Qed.

  (** InflA_CallF.hpkA (the plain loop's read-through premise) at the body's context, from HPZ at m' *)
  Theorem HPK_ofZA : forall (v : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.icvA) (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (LB LBL : list ablk3) (FK : list OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablock)
      (m' : word -> option byte) (put0 : Z),
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_LB v = FKBo0 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_NF v) :: map OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.to_ablock (LB ++ LBL) ++ FK ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_infwEntry.infw_fkokA (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_L v) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_NF v) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_fake (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_L v) mod 8 = 0 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ictxA v -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc.ZcHpA.HPZ AI v RNG m' -> 0 <= put0 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_CallF.hpkA v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc.ZcHpA.HPZ AI) RNG m' put0.
  Proof using FSH FBLK.
    intros v RNG LB LBL FK m' put0 ELB FOK F8 C HM H0 M1 M2 p Hp AG1 GR1 MF.
    destruct (A_infwHPtop.nf_okA v LB LBL FK ELB FOK F8) as (NB & S1 & S2).
    pose proof (ZcHpmfA.HP_enIZ AI FSH FBLK v RNG m' M1 C HM NB S1 S2 AG1 GR1) as HM1.
    exact (ZcHpmfA.HP_mfSIZ AI FSH FBLK v RNG put0 p M1 M2 C HM1 MF H0 Hp).
  Qed.

  (** InflA_CallAh.hpkAH (the header loop's) likewise, the record's ranges in live blocks *)
  Theorem HPKH_ofZA : forall (v : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.icvA) (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (LB LBL : list ablk3) (FK : list OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablock)
      (hb : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflHdSA.hbufsA) (g : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.GzHeader.gz_header)
      (m' : word -> option byte) (put0 : Z),
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_LB v = FKBo0 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_NF v) :: map OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.to_ablock (LB ++ LBL) ++ FK ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_infwEntry.infw_fkokA (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_L v) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_NF v) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_fake (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_L v) mod 8 = 0 ->
    Forall (fun iv => OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_infwHPA.inblkI (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_LB v) (fst iv) (snd iv - fst iv)) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_infwHPA.hfp_ivlsA (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_hd v) hb g) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ictxA v -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc.ZcHpA.HPZ AI v RNG m' -> 0 <= put0 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_CallAh.hpkAH v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc.ZcHpA.HPZ AI) hb RNG m' g put0.
  Proof using FSH FBLK.
    intros v RNG LB LBL FK hb g m' put0 ELB FOK F8 HB C HM H0 M1 M2 p Hp AG1 GR1 MF.
    destruct (A_infwHPtop.nf_okA v LB LBL FK ELB FOK F8) as (NB & S1 & S2).
    pose proof (ZcHpmfA.HP_enIZ AI FSH FBLK v RNG m' M1 C HM NB S1 S2 AG1 GR1) as HM1.
    exact (ZcHpmfA.HP_mfSHIZ AI FSH FBLK v RNG hb g put0 p M1 M2 C HB HM1 MF H0 Hp).
  Qed.
End ZHPtop.
End FXG.
