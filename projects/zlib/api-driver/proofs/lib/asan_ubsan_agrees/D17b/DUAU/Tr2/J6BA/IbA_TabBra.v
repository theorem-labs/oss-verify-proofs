(*            (shared C5               , rules                ):                                ,                 11-15 text                             (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*     (          P1,                  ): the shadow offsets of the static table range (11-15 literals 19032 / 19076) named
   as addr! (AddrAU.d_inflate_table__lbase / 8) and the range end / 8,          's ASan r2 forms. *)
(*     (          P1,               ): the 11-15 decimal address literals named in          's ASan r2 forms (AddrAU names;
   addr! = Lib.AddrEval, the value as a literal): image range img_lo / img_hi, A_SHGOT / A_SHVAR, img_hi / 8, the order table
   d_inflateBack__order; values (u16 bounds, loop bounds, FAKESZ / 8) are kept. *)
(* RETARGET (          P1, claim                         ): retarget_r5 REVIEW literals named by hand: inflate_table's
   static tables lbase / lext / dbase / dext (11-15 AddrA d_inflate_table__* l.2447-2450) -> AddrAU.d_inflate_table__*
   (     AddrAU l.2428-2431); the table range end dext + 0x40 -> (AddrAU.d_inflate_table__dext + 0x40) (same 0x60 spacing
   and 352-byte range on both images). *)
(*                             (      ): over                                                               1 border Require(s) re-pointed at the twin's D17b/ texts, 1 line(s) changed; nothing else differs *)
(* DRAFT of the both twin (b3, seat of             ): NOT BUILT, NOT REVIEWED. Made by                   from the ASan template                   (md5         ) with the patch list                             (14 patches). the bridge from the both inflate_table contract to TABLE's call hypothesis; numbers only: the four static tables' addresses (AddrAU.d_inflate_table__lbase .. (AddrAU.d_inflate_table__dext + 0x40), as the both                     has them) and their shadow bytes' bounds, the callees' stack ITSTK_a = 4528 (the both ITFR_a = 256) with its two word counts 1482 / 566, the image's length        , IBFIX's six conjuncts. The header's words are the template's. *)
(* reloc14 a289cfd0bb6ed7c2b80eec48bd335e9d *)
(* ZIB_A, arm group TABLE (       ,           ;           (b), g-residue's        and        answers): the bridge
   from ASan inflate_table's footprint-form contract (J6A/Callee6iaF.itable_run6aF) to TABLE's call hypothesis
   IbA_TabIa.itcall_ib, so ITC stops being a Section hypothesis of TABLE's arm.
   - HP is J6A/ItRec6a.itb_mem (the heap, the static tables' shadows, the callee stack's shadow writable) at the
     callees' sp bc_CSP v; the call constants (itb_cst) and the footprint part (itb_fp) are Section hypotheses the
     whole-call composition discharges, as is ib_fkapart: the fake region and its shadow lie apart from every range
     IBMEM reads, from inflateBack's frame and from the callees' stack and its shadow. r1 (         ,           
           ): use-after-return puts next's slot (NF + 32), the z_stream and the ctx in fake frames, so those ranges and
     their shadows (ib_live) are taken out of the fake region in ib_fkapart (frg_minus), and the bridge keeps them
     through inflate_table's fk_keep_out instead (IBL: they lie in fake blocks of LB).
   - The scratch list is fake_out L (IbA_FrSa.ib_mframeS): on the fake path the fake region, its shadow and the slot
     flag stay changed after the call.
   - ibmem_itcall: IBMEM after the call, for the state with the new code table and work, from IbMem6a.ibmem_gen3
     over the call's write set fake_out L ++ stk_out CSP ITSTK_a ++ the three state areas.
   r7 (       , TABS for           's ZIB_A,       ): itcall_ib_of_itableQ's QK takes the call's pb (lenbits or
   distbits, S + 136 or S + 140); r1's QK quantified every pb, so no fact on a memory cell could meet it. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Mem Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState Inftrees InflateArms InfBack.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require InftreesCoverage.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import RTlsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowWrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import FrameA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import RtCellsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowE1.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Callee6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require ShadowSym. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require FrameHeapA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AFake_iface. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require Callee6i.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import Rod6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import Callee6ia. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import Callee6iaF. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import ItRec6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require ZArmsGen.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbLib6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbMem6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbStk6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbFp6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_FrSa. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_TabIa.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require LiaFastL.   (*     (         ): LiaFastL.lia_fast by name in the two 30 s lia sentences (the ASan twin's SLOW rows l.446 / 576); Required, not Imported *)
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache.

Lemma in_franges_app : forall (F1 F2 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.franges) (x : Z), OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.in_franges (F1 ++ F2) x <-> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.in_franges F1 x \/ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.in_franges F2 x.
Proof.
  induction F1 as [|[lo n] F1 IH]; intros F2 x; cbn [app in_franges]; [tauto|]. rewrite IH. tauto.
Qed.

(* an 8-aligned object of 8-aligned length has length / 8 shadow bytes *)
Lemma nshz8b : forall P n, 0 <= P -> P mod 8 = 0 -> 0 < n -> n mod 8 = 0 -> Z.of_nat (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.nshz P n) = n / 8.
Proof.
  intros P n H0 H8 H1 H2. unfold nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
  rewrite Z2Nat.id by (Z.to_euclidean_division_equations; lia). Z.to_euclidean_division_equations; lia.
Qed.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.
Context {rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.runConstT}.

(** franges minus franges: [minus1] cuts one hole out of one interval (empty pieces have no member) *)
Definition minus1 (iv h : Z * Z) : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.franges :=
  let '(lo, n) := iv in let '(hlo, hn) := h in
  [(lo, Z.min (lo + n) hlo - lo); (Z.max lo (hlo + hn), lo + n - Z.max lo (hlo + hn))].
Fixpoint frg_minus (F K : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.franges) : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.franges :=
  match K with [] => F | h :: K' => frg_minus (flat_map (fun iv => minus1 iv h) F) K' end.

Lemma minus1_ok : forall iv h x, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.in_franges (minus1 iv h) x <-> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.in_franges [iv] x /\ ~ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.in_franges [h] x.
Proof. intros [lo n] [hlo hn] x. cbn [minus1 in_franges]. split; intros H; lia. Qed.

Lemma flat_minus_ok : forall F h x,
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.in_franges (flat_map (fun iv => minus1 iv h) F) x <-> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.in_franges F x /\ ~ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.in_franges [h] x.
Proof.
  induction F as [|iv F IH]; intros h x; cbn [flat_map]; [cbn [in_franges]; tauto|].
  rewrite in_franges_app, minus1_ok, IH. cbn [in_franges]. tauto.
Qed.

Lemma frg_minus_ok : forall K F x, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.in_franges (frg_minus F K) x <-> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.in_franges F x /\ ~ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.in_franges K x.
Proof.
  induction K as [|h K IH]; intros F x; cbn [frg_minus]; [cbn [in_franges]; tauto|].
  rewrite IH, flat_minus_ok. cbn [in_franges]. tauto.
Qed.

Lemma in_franges_dec : forall (F : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.franges) x, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.in_franges F x \/ ~ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.in_franges F x.
Proof.
  induction F as [|[lo n] F IH]; intros x; cbn [in_franges]; [right; tauto|].
  destruct (IH x) as [H|H]; [left; right; exact H|].
  destruct (Z_le_gt_dec lo x); destruct (Z_lt_ge_dec x (lo + n)); [left; left; lia| | |]; right; intros [H'|H']; lia || tauto.
Qed.

(** the ranges IBMEM reads inside fake frames when use-after-return is on: next's slot in inflateBack's class-0
    frame NF, the z_stream and the ctx in dsl_step's frame, and their shadows *)
Definition ib_live (v : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.ibcv) : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.franges :=
  [(OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.bc_NF v + 32, 8); (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.bc_ZP v, 112); (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.bc_CP v, 48); (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.bc_NF v + 32), 1);
   (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.bc_ZP v), Z.of_nat (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.nshz (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.bc_ZP v) 112)); (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.bc_CP v), Z.of_nat (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.nshz (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.bc_CP v) 48))].

(** r1: the fake region and its shadow, but ib_live, lie apart from every range IBMEM reads; the whole fake region
    and its shadow lie apart from inflateBack's frame, the state block, and the callees' stack and its shadow *)
Definition ib_fkapart (v : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.ibcv) (L : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.alayout) : Prop :=
  (forall a n, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbMem6a.ib_rd v a n -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.disj_franges (frg_minus (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FrameA.fake_out L) (ib_live v)) a n)
  /\ (forall a n, ((OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.fa_of (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.bc_sp v) <= a /\ a + n <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.bc_sp v) \/ (a = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.bc_S v /\ n = 7176)
                  \/ (a = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.bc_CSP v - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.IB_CSTK /\ n = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.IB_CSTK)
                  \/ (a = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.bc_CSP v - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.IB_CSTK) /\ n = Z.of_nat (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.nshz (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.bc_CSP v - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.IB_CSTK) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.IB_CSTK))) ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.disj_franges (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FrameA.fake_out L) a n).

(** r1: ib_live's application ranges lie in fake blocks of the list handed to inflate_table *)
Definition ib_liveA (v : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.ibcv) (LB : list OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablock) : Prop :=
  forall a, (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.bc_NF v + 32 <= a < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.bc_NF v + 40 \/ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.bc_ZP v <= a < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.bc_ZP v + 112 \/ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.bc_CP v <= a < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.bc_CP v + 48) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.in_fake LB a.

(** inflate_table's three state areas (Callee6ia's post), for *bits at pb *)
Definition it_areas (S pb : Z) : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.franges := [(S + 808, 7144 - 792); (S + 160, 8); (pb, 4)].

Section Br.
  Variable v : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.ibcv.
  Hypothesis C : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.ibctx v.
  Variable L : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.alayout.
  Hypothesis DJF : ib_fkapart v L.
  Local Abbreviation sp := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.bc_sp v). Local Abbreviation ZP := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.bc_ZP v).
  Local Abbreviation S := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.bc_S v). Local Abbreviation CP := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.bc_CP v). Local Abbreviation W := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.bc_W v).
  Local Abbreviation WN := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.bc_WN v). Local Abbreviation NF := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.bc_NF v). Local Abbreviation CSP := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.bc_CSP v).
  Local Abbreviation INP := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.bc_INP v). Local Abbreviation INN := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.bc_INN v).
  Local Abbreviation NIN := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.bc_NIN v). Local Abbreviation NN := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.bc_NN v).
  Local Abbreviation FA := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.fa_of (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.bc_sp v)).
  Local Abbreviation CS := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.bc_CSP v - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.IB_CSTK).

  Lemma ITSTK_eq : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.Callee6ia.ITSTK_a = 4528.
  Proof. unfold ITSTK_a, ITFR_a, Callee6a.AM_STK. reflexivity. Qed.

  (* the call's stack window and its shadow lie in the callees' 16 KiB and its shadow *)
  Lemma stk_it_sub : forall x, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.in_franges (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StackA.stk_out CSP OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.Callee6ia.ITSTK_a) x -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.in_franges (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StackA.stk_out CSP OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.IB_CSTK) x.
  Proof using C.
    intros x H. pose proof (bx_CSP v C) as (CC1 & CC2 & CC3). rewrite ITSTK_eq in H. unfold stk_out, IB_CSTK in *.
    assert (Hm0 : (CSP - 16384) mod 8 = 0).
    { replace (CSP - 16384) with (CSP + (-2048) * 8) by lia. rewrite Z.mod_add by lia. Z.to_euclidean_division_equations; lia. }
    assert (Hm4 : (CSP - 4528) mod 8 = 0).
    { replace (CSP - 4528) with (CSP + (-566) * 8) by lia. rewrite Z.mod_add by lia. Z.to_euclidean_division_equations; lia. }
    pose proof (shadow_of_al (CSP - 16384) 1482 Hm0 ltac:(lia) ltac:(lia)) as E1.
    replace (CSP - 16384 + 8 * 1482) with (CSP - 4528) in E1 by lia.
    pose proof (nshz_al (CSP - 4528) 566 Hm4 ltac:(lia) ltac:(lia)) as E2. replace (8 * 566) with 4528 in E2 by lia.
    pose proof (nshz_al (CSP - 16384) 2048 Hm0 ltac:(lia) ltac:(lia)) as E3. replace (8 * 2048) with 16384 in E3 by lia.
    rewrite E1, E2 in H. rewrite E3. change (Z.of_nat (Z.to_nat 566)) with 566 in H.
    change (Z.of_nat (Z.to_nat 2048)) with 2048. cbn [in_franges] in *. lia.
  Qed.

  Lemma rd_stk : forall a n, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbMem6a.ib_rd v a n -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.disj_franges (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StackA.stk_out CSP OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.Callee6ia.ITSTK_a) a n.
  Proof using C. intros a n H x Hx Hin. exact (ib_rd_cstk v C a n H x Hx (stk_it_sub x Hin)). Qed.

  Lemma rd_fk : forall a n, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbMem6a.ib_rd v a n -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.disj_franges (frg_minus (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FrameA.fake_out L) (ib_live v)) a n.
  Proof using DJF. intros a n H. exact (proj1 DJF a n H). Qed.

  (* a range IBMEM reads, apart from the state block, is apart from the call's write set *)
  Lemma rd_out : forall pb a n, (pb = S + 136 \/ pb = S + 140) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbMem6a.ib_rd v a n ->
    (forall x, a <= x < a + n -> ~ (S <= x < S + 7176)) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.disj_franges (frg_minus (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FrameA.fake_out L) (ib_live v) ++ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StackA.stk_out CSP OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.Callee6ia.ITSTK_a ++ it_areas S pb) a n.
  Proof using C DJF.
    intros pb a n Hpb H HS x Hx Hin. apply in_franges_app in Hin. destruct Hin as [Hin|Hin]; [exact (rd_fk a n H x Hx Hin)|].
    apply in_franges_app in Hin. destruct Hin as [Hin|Hin]; [exact (rd_stk a n H x Hx Hin)|].
    apply (HS x Hx). unfold it_areas in Hin. cbn [in_franges] in Hin. lia.
  Qed.

  (* a range inside the state block, apart from the three areas, is apart from the call's write set *)
  Lemma S_out : forall pb o k, 0 <= o -> o + k <= 7176 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.disj_franges (it_areas S pb) (S + o) k ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.disj_franges (frg_minus (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FrameA.fake_out L) (ib_live v) ++ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StackA.stk_out CSP OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.Callee6ia.ITSTK_a ++ it_areas S pb) (S + o) k.
  Proof using C DJF.
    intros pb o k Ho Hk HA x Hx Hin.
    assert (Hrd : ib_rd v (S + o) k) by (unfold ib_rd; right; right; right; left; lia).
    apply in_franges_app in Hin. destruct Hin as [Hin|Hin]; [exact (rd_fk _ _ Hrd x Hx Hin)|].
    apply in_franges_app in Hin. destruct Hin as [Hin|Hin]; [exact (rd_stk _ _ Hrd x Hx Hin) | exact (HA x Hx Hin)].
  Qed.

  (** IBMEM after inflate_table's call, for the state with the new code table and work *)
  Lemma ibmem_itcall : forall (b : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.ibst) (I0 : Z) (M M' : word -> option byte) (pb : Z) (tbl wk : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr),
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.IBMEM v b I0 M -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_mode (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_s (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b)) = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.TABLE -> (pb = S + 136 \/ pb = S + 140) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.agree_out (frg_minus (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FrameA.fake_out L) (ib_live v) ++ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StackA.stk_out CSP OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.Callee6ia.ITSTK_a ++ it_areas S pb) M M' ->
    (forall x : word, M x <> None -> M' x <> None) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M' ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StackA.stk_shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M' CSP OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.Callee6ia.ITSTK_a ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M' (S + 168) 2 2 320 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_lens (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_s (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b)))) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M' (S + 1384) 4 4 1444 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get tbl) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M' (S + 808) 2 2 288 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get wk) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_len tbl = 1444 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_len wk = 288 ->
    (forall i, 0 <= i < 1444 -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get tbl i < 2 ^ 32) -> (forall i, 0 <= i < 288 -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get wk i < 65536) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.IBMEM v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.bset_w b (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.wset_s (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iset_work (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iset_codes (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_s (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b)) tbl) wk))) I0 M'.
  Proof using C DJF.
    intros b I0 M M' pb tbl wk HM Hmode Hpb HA HG Hinv Hstk Cl Ct Cw Lt Lw Bt Bw.
    pose proof (bx_S v C) as (CS1 & CS2 & CS3). pose proof (bx_ZP v C) as (CZ1 & CZ2 & CZ3).
    pose proof (bx_CP v C) as (CC1 & CC2 & CC3). pose proof (bx_NF v C) as (CNF1 & CNF2 & CNF3).
    pose proof (bx_INP v C) as (CI1 & CI2 & CI3). pose proof (bx_NIN v C) as (CN1 & CN2 & CN3 & _).
    pose proof (bx_W v C) as (CW1 & CW2 & CW3). pose proof (bx_CSP v C) as (CQ1 & CQ2 & CQ3).
    pose proof (bx_sp v C) as (Csp1 & Csp2 & Csp3 & Csp4).
    pose proof (fa_of_bounds (bc_sp v)) as (Fa1 & Fa2). unfold IB_SAVE in Fa1, Fa2, Csp1.
    pose proof (bx_am v C) as (Am_C & Am_F & Am_N & Am_Z & Am_S & _ & Am_W & _).
    set (F := frg_minus (fake_out L) (ib_live v) ++ stk_out CSP ITSTK_a ++ it_areas S pb) in *.
    set (s := w_s (b_w b)) in *.
    set (s' := iset_work (iset_codes s tbl) wk).
    (* the old IBMEM's ranges apart from the state block *)
    assert (DJsw : forall a n, ib_rd_sw v a n -> disj_franges F a n).
    { intros a n H. apply (rd_out pb a n Hpb).
      - unfold ib_rd_sw, ib_rd in *. destruct H as [H|[[]|[H|[[]|[H|[[]|H]]]]]].
        + left. destruct H as [[H|H]|H]; [left; lia | left; lia | right; lia].
        + right; right; left. lia.
        + right; right; right; right; left. lia.
        + right; right; right; right; right; right. exact H.
      - pose proof (ib_rd_sw_S v C 0 7176 a n ltac:(lia) ltac:(lia) H) as H0. rewrite Z.add_0_r in H0.
        intros x Hx Hs. exact (H0 x Hx ltac:(cbn [in_franges]; lia)). }
    assert (DJo : forall a n, ib_rd v a n -> (forall x, a <= x < a + n -> ~ (S <= x < S + 7176)) -> disj_franges F a n)
      by exact (fun a n => rd_out pb a n Hpb).
    (* zlib 1.4 (unit-d           ): the gaps of the 1.4 it_areas: pb's [S + 136, S + 144), [S + 160, S + 168) and
       [S + 808, S + 7160) (the 1.3.1 bounds plus 16) *)
    assert (DJS : forall o k, 0 <= o -> o + k <= 7176 ->
                    (o + k <= 136 \/ (144 <= o /\ o + k <= 160) \/ (168 <= o /\ o + k <= 808) \/ 7160 <= o) ->
                    disj_franges F (S + o) k).
    { intros o k Ho Hk Hd. apply (S_out pb o k Ho Hk). intros x Hx Hin. unfold it_areas in Hin.
      cbn [in_franges] in Hin. lia. }
    (* the new state's fields *)
    assert (Em : is_mode s' = is_mode s) by reflexivity.
    pose proof (bm_arrs _ _ _ _ HM) as (Ll & Lw0 & Lc0 & _ & _ & _ & Bl & _ & _ & Cwn & Csn).
    change (bset_w b (wset_s (b_w b) s')) with (mkB (wset_s (b_w b) s') (b_i b) (b_o b)).
    apply (ibmem_gen3 v b (wset_s (b_w b) s') (b_i b) I0 I0 M M' F C HM HA HG Hinv DJsw);
      cbn [wset_s w_s w_r w_c].
    - (* the callees' 16 KiB: the old lower part and the call's upper part *)
      unfold stk_shz0 in *. rewrite ITSTK_eq in Hstk. unfold IB_CSTK in *.
      assert (Hm0 : (CSP - 16384) mod 8 = 0) by (Z.to_euclidean_division_equations; lia).
      assert (Hm4 : (CSP - 4528) mod 8 = 0) by (Z.to_euclidean_division_equations; lia).
      assert (HP0 : 0 <= CSP - 16384) by lia. assert (HP4 : 0 <= CSP - 4528) by lia.
      pose proof (nshz8b (CSP - 16384) 11856 HP0 Hm0 ltac:(lia) eq_refl) as N11. change (11856 / 8) with 1482 in N11.
      pose proof (nshz8b (CSP - 16384) 16384 HP0 Hm0 ltac:(lia) eq_refl) as N16. change (16384 / 8) with 2048 in N16.
      pose proof (nshz8b (CSP - 4528) 4528 HP4 Hm4 ltac:(lia) eq_refl) as N4. change (4528 / 8) with 566 in N4.
      pose proof (shadow_of_al (CSP - 16384) 1482 Hm0 ltac:(lia) ltac:(lia)) as E1.
      replace (CSP - 16384 + 8 * 1482) with (CSP - 4528) in E1 by lia.
      pose proof (bm_sh _ _ _ _ HM) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Stk).
      unfold stk_shz0, IB_CSTK in Stk.
      pose proof (shz0_split M (CSP - 16384) 1482 566 Hm0 ltac:(lia) ltac:(lia) ltac:(lia)) as SPM.
      pose proof (shz0_split M' (CSP - 16384) 1482 566 Hm0 ltac:(lia) ltac:(lia) ltac:(lia)) as SPM'.
      replace (8 * (1482 + 566)) with 16384 in SPM, SPM' by lia.
      replace (8 * 1482) with 11856 in SPM, SPM' by lia. replace (8 * 566) with 4528 in SPM, SPM' by lia.
      replace (CSP - 16384 + 11856) with (CSP - 4528) in SPM, SPM' by lia.
      destruct (proj1 SPM Stk) as (Lo & _).
      apply (proj2 SPM'). split; [| exact Hstk].
      apply (shz0_agree s6a_segs F M M' _ _ HA); [| exact Lo].
      rewrite N11. intros x Hx Hin. apply in_franges_app in Hin. destruct Hin as [Hin|Hin].
      + apply (proj2 DJF (shadow_of (CSP - IB_CSTK)) (Z.of_nat (nshz (CSP - IB_CSTK) IB_CSTK))
                 ltac:(right; right; right; split; reflexivity) x); [| exact (proj1 (proj1 (frg_minus_ok _ _ _) Hin))].
        unfold IB_CSTK. rewrite N16. lia.
      + apply in_franges_app in Hin. destruct Hin as [Hin|Hin].
        * rewrite ITSTK_eq in Hin. unfold stk_out in Hin. rewrite N4, E1 in Hin.
          cbn [in_franges] in Hin. destruct Hin as [Hin|[Hin|[]]]; [| lia].
          assert (AmT : amem_rng (CSP - 4528) 4528) by (unfold amem_rng in *; lia).
          assert (AmL : amem_rng (CSP - 16384) 11856) by (unfold amem_rng in *; lia).
          apply (ShadowSym.shadow_rng_apart (CSP - 4528) 4528 (CSP - 16384) 11856 AmT AmL ltac:(lia) x);
            [rewrite N11; exact Hx | cbn [in_franges]; left; exact Hin].
        * unfold it_areas in Hin. cbn [in_franges] in Hin.
          assert (AmL : amem_rng (CSP - 16384) 11856) by (unfold amem_rng in *; lia).
          apply (no_shadow_in S 7176 (CSP - 16384) 11856 x Am_S AmL ltac:(lia) ltac:(lia)).
          rewrite N11. exact Hx.
    - (* the state block and the window *)
      unfold ib_sfields. subst s'.
      cbn [iset_work iset_codes is_mode is_last is_wsize is_whave is_window].
      split; [eapply cell_agree_out; [exact HA | apply DJS; cbn [Z.of_nat Pos.of_succ_nat Pos.succ]; lia | lia
                                    | cbn [Z.of_nat Pos.of_succ_nat Pos.succ]; lia | exact (bm_mode _ _ _ _ HM)]|].
      split; [eapply cell_agree_out; [exact HA | apply DJS; cbn [Z.of_nat Pos.of_succ_nat Pos.succ]; lia | lia
                                    | cbn [Z.of_nat Pos.of_succ_nat Pos.succ]; lia | exact (bm_last _ _ _ _ HM)]|].
      split; [eapply cell_agree_out; [exact HA | apply DJS; cbn [Z.of_nat Pos.of_succ_nat Pos.succ]; lia | lia
                                    | cbn [Z.of_nat Pos.of_succ_nat Pos.succ]; lia | exact (bm_wsize _ _ _ _ HM)]|].
      split; [eapply cell_agree_out; [exact HA | apply DJS; cbn [Z.of_nat Pos.of_succ_nat Pos.succ]; lia | lia
                                    | cbn [Z.of_nat Pos.of_succ_nat Pos.succ]; lia | exact (bm_whave _ _ _ _ HM)]|].
      split; [eapply cell_agree_out; [exact HA | apply DJS; cbn [Z.of_nat Pos.of_succ_nat Pos.succ]; lia | lia
                                    | cbn [Z.of_nat Pos.of_succ_nat Pos.succ]; lia | exact (bm_window _ _ _ _ HM)]|].
      split.
      { eapply cells_agree_out; [exact HA | | lia | lia | lia | exact (bm_win _ _ _ _ HM)].
        apply DJo; [unfold ib_rd; right; right; right; right; right; left; lia|].
        pose proof (bx_d_SW v C). intros x Hx. lia. }
      split; [intros Hl; rewrite Hmode in Hl; unfold TABLE, LEN in Hl; lia|].
      unfold ibarrs. cbn [iset_work iset_codes is_lens is_work is_codes is_wnext is_sane].
      split; [exact Ll|]. split; [exact Lw|]. split; [exact Lt|].
      split; [exact Cl|]. split; [exact Cw|]. split; [exact Ct|].
      split; [exact Bl|]. split; [exact Bw|]. split; [exact Bt|].
      split; [eapply cell_agree_out; [exact HA | apply DJS; cbn [Z.of_nat Pos.of_succ_nat Pos.succ]; lia | lia
                                    | cbn [Z.of_nat Pos.of_succ_nat Pos.succ]; lia | exact Cwn]|].
      eapply cell_agree_out; [exact HA | apply DJS; cbn [Z.of_nat Pos.of_succ_nat Pos.succ]; lia | lia
                             | cbn [Z.of_nat Pos.of_succ_nat Pos.succ]; lia | exact Csn].
    - (* BOTH (b3): put is the exact frame cell FA + 328 (IBMEM's bm_put) *)
      eapply cell_agree_out; [exact HA | | lia | cbn [Z.of_nat Pos.of_succ_nat Pos.succ]; lia
                             | exact (bm_put _ _ _ _ HM)].
      apply DJo; [unfold ib_rd; left; left; cbn [Z.of_nat Pos.of_succ_nat Pos.succ]; lia|].
      intros x Hx. cbn [Z.of_nat Pos.of_succ_nat Pos.succ] in Hx.
      exact (fun H => proj1 (proj2 (bx_d_sS v C x H)) ltac:(lia)).
    - eapply cell_agree_out; [exact HA | | lia | cbn [Z.of_nat Pos.of_succ_nat Pos.succ]; unfold IB_NFR in *; lia
                             | exact (bm_next _ _ _ _ HM)].
      apply DJo; [unfold ib_rd; right; left; cbn [Z.of_nat Pos.of_succ_nat Pos.succ]; lia|].
      intros x Hx. cbn [Z.of_nat Pos.of_succ_nat Pos.succ] in Hx.
      exact (fun H => proj2 (proj2 (bx_d_sS v C x H)) ltac:(unfold IB_NFR; lia)).
    - pose proof (bm_in _ _ _ _ HM) as Cin. pose proof (bm_inrng _ _ _ _ HM) as (Hh0 & Hr).
      pose proof (bx_d_IS v C). pose proof (bx_d_NS v C).
      destruct Hr as [Hr | [Hr | Hr]].
      + intros i Hi. rewrite Hr in Hi. lia.
      + eapply cells_agree_out; [exact HA | | lia | lia | lia | exact Cin].
        apply DJo; [unfold ib_rd; right; right; right; right; right; right; right; left; lia|].
        intros x Hx. lia.
      + eapply cells_agree_out; [exact HA | | lia | lia | lia | exact Cin].
        apply DJo; [unfold ib_rd; right; right; right; right; right; right; left; lia|].
        intros x Hx. lia.
    - exact (bm_inrng _ _ _ _ HM).
    - destruct (bm_ctx _ _ _ _ HM) as (_ & C8 & _). pose proof (bx_d_SC v C).
      eapply cell_agree_out; [exact HA | | lia | cbn [Z.of_nat Pos.of_succ_nat Pos.succ]; lia | exact C8].
      apply DJo; [unfold ib_rd; right; right; right; right; left; cbn [Z.of_nat Pos.of_succ_nat Pos.succ]; lia|].
      intros x Hx. cbn [Z.of_nat Pos.of_succ_nat Pos.succ] in Hx. lia.
    - destruct (bm_ctx _ _ _ _ HM) as (_ & _ & C12 & _). pose proof (bx_d_SC v C).
      eapply cell_agree_out; [exact HA | | lia | cbn [Z.of_nat Pos.of_succ_nat Pos.succ]; lia | exact C12].
      apply DJo; [unfold ib_rd; right; right; right; right; left; cbn [Z.of_nat Pos.of_succ_nat Pos.succ]; lia|].
      intros x Hx. cbn [Z.of_nat Pos.of_succ_nat Pos.succ] in Hx. lia.
    - intros Hs. destruct (bm_inp _ _ _ _ HM Hs) as (Hz & Hc). split; [exact Hz|].
      pose proof (bx_d_IS v C).
      eapply cells_agree_out; [exact HA | | lia | lia | lia | exact Hc].
      apply DJo; [unfold ib_rd; right; right; right; right; right; right; left; lia|].
      intros x Hx. lia.
    - destruct (bm_zs _ _ _ _ HM) as ((ma & Cm) & _). exists ma. pose proof (bx_d_ZS v C).
      eapply cell_agree_out; [exact HA | | lia | cbn [Z.of_nat Pos.of_succ_nat Pos.succ]; lia | exact Cm].
      apply DJo; [unfold ib_rd; right; right; left; cbn [Z.of_nat Pos.of_succ_nat Pos.succ]; lia|].
      intros x Hx. cbn [Z.of_nat Pos.of_succ_nat Pos.succ] in Hx. lia.
  Qed.
End Br.

(** the bridge: inflate_table's footprint-form contract gives TABLE's itcall_ib, with HP the record's memory part at
    the callees' sp and the scratch list fake_out L *)
Section BrT.
  Variable v : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.ibcv.
  Hypothesis C : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.ibctx v.
  Variable RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint.
  Hypothesis FP : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbFp6a.IBFP v RNG.
  Variable AHEAPa : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.alayout -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.astate -> list OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablock -> (word -> option byte) -> Prop.
  Hypothesis ITF : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.Callee6iaF.itable_run6aF AHEAPa.
  Variable L : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.alayout.
  Variable st : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.astate.
  Variable LB : list OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablock.
  Hypothesis CST : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.ItRec6a.itb_cst L LB (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.bc_CSP v) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.bc_S v) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.bc_R0 v) 4).
  Hypothesis FPK : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.ItRec6a.itb_fp L RNG.
  Hypothesis DJF : ib_fkapart v L.
  Hypothesis IBL : ib_liveA v LB.
  Local Abbreviation sp := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.bc_sp v). Local Abbreviation S := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.bc_S v). Local Abbreviation CSP := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.bc_CSP v).
  Local Abbreviation FA := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.fa_of (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.bc_sp v)).
  Local Abbreviation CS := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.bc_CSP v - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.IB_CSTK).

  Theorem itcall_ib_of_itable : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_TabIa.itcall_ib v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.ItRec6a.itb_mem AHEAPa L RNG st LB (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.bc_CSP v)) RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FrameA.fake_out L).
  Proof using C FP ITF CST FPK DJF IBL.
    unfold itcall_ib.
    intros b I0 M R ty lo codes nx bits pb ra HM HP HF Hmode G10 G11 G12 G13 G14 G15 G1 GRET Gpb C144 Cpb Glo Gloc Gc
           GL15 GtyC GtyD Gbits Gnx Groom.
    cbv zeta.
    destruct HP as [Hheap Htlb Htle Htdb Htde Hstw].
    pose proof CST as [Ctp Clo Chi CSu Clb Cfk CSb CSf].
    pose proof HF as (F2 & F8 & F9 & F23 & F3 & F4).
    pose proof (bx_S v C) as (CS1 & CS2 & CS3). pose proof (bx_CSP v C) as (CQ1 & CQ2 & CQ3).
    pose proof (bx_sp v C) as (Csp1 & Csp2 & Csp3 & Csp4).
    pose proof (fa_of_bounds (bc_sp v)) as (Fa1 & Fa2). unfold IB_SAVE in Fa1, Fa2, Csp1.
    pose proof (bx_am v C) as (Am_C & Am_F & Am_N & Am_Z & Am_S & _).
    pose proof (bm_arrs _ _ _ _ HM) as (Ll & Lw & Lc & Cl & Cw & Cc & Bl & Bw & Bc & _ & _).
    pose proof (bm_sh _ _ _ _ HM) as (_ & _ & ZS & _ & _ & _ & _ & _ & _ & _ & _ & _ & Stk).
    pose proof ITSTK_eq as HK.
    unfold IB_CSTK in Am_C, CQ1.
    assert (Hm0 : (CSP - 16384) mod 8 = 0) by (Z.to_euclidean_division_equations; lia).
    assert (Hm4 : (CSP - 4528) mod 8 = 0) by (Z.to_euclidean_division_equations; lia).
    assert (HP0 : 0 <= CSP - 16384) by lia. assert (HP4 : 0 <= CSP - 4528) by lia.
    (* the callees' upper 4528 bytes: their shadow is zero, they are mapped and client memory, and in the footprint *)
    assert (Stk4 : stk_shz0 s6a_segs M CSP ITSTK_a).
    { unfold stk_shz0 in *. rewrite HK. unfold IB_CSTK in Stk.
      pose proof (shz0_split M (CSP - 16384) 1482 566 Hm0 HP0 ltac:(lia) ltac:(lia)) as SPM.
      replace (8 * (1482 + 566)) with 16384 in SPM by lia. replace (8 * 566) with 4528 in SPM by lia.
      replace (CSP - 16384 + 8 * 1482) with (CSP - 4528) in SPM by lia.
      exact (proj2 (proj1 SPM Stk)). }
    assert (Map4 : mapped M (CSP - ITSTK_a) ITSTK_a).
    { apply (mapped_sub M _ _ _ _ (bm_map_cs _ _ _ _ HM)); rewrite HK; unfold IB_CSTK; lia. }
    assert (Am4 : amem_rng (CSP - ITSTK_a) ITSTK_a) by (rewrite HK; unfold amem_rng in *; lia).
    assert (Fp4 : rng RNG (CSP - ITSTK_a) ITSTK_a).
    { apply (rng_sub RNG _ _ _ _ (fp_cstk v RNG FP)); rewrite HK; unfold IB_CSTK; lia. }
    assert (Fs4 : rng RNG (shadow_of (CSP - ITSTK_a)) (Z.of_nat (nshz (CSP - ITSTK_a) ITSTK_a))).
    { pose proof (fp_sh v RNG FP (CSP - IB_CSTK) IB_CSTK ltac:(left; cbn; tauto)) as H.
      unfold IB_CSTK in H. rewrite HK.
      pose proof (nshz8b (CSP - 16384) 16384 HP0 Hm0 ltac:(lia) eq_refl) as N16. change (16384 / 8) with 2048 in N16.
      pose proof (nshz8b (CSP - 4528) 4528 HP4 Hm4 ltac:(lia) eq_refl) as N4. change (4528 / 8) with 566 in N4.
      pose proof (shadow_of_al (CSP - 16384) 1482 Hm0 HP0 ltac:(lia)) as E1.
      replace (CSP - 16384 + 8 * 1482) with (CSP - 4528) in E1 by lia.
      rewrite N16 in H. rewrite N4, E1. apply (rng_sub RNG _ _ _ _ H); lia. }
    assert (FsT : rng RNG (shadow_of AddrAU.d_inflate_table__lbase) (Z.of_nat (nshz AddrAU.d_inflate_table__lbase 352))).
    { pose proof (fp_shimg v RNG FP) as H.
      rewrite (nshz8b AddrAU.img_lo (AddrAU.img_hi - AddrAU.img_lo) ltac:(lia) eq_refl ltac:(lia) eq_refl) in H.
      rewrite (nshz8b AddrAU.d_inflate_table__lbase 352 ltac:(lia) eq_refl ltac:(lia) eq_refl).
      rewrite !ShadowSym.shadow_of_div in *. change (2 ^ 3) with 8 in *.
      apply (rng_sub RNG _ _ _ _ H); Z.to_euclidean_division_equations; lia. }
    pose proof (ITF L RNG st LB M R ty S lo codes nx bits pb CSP ra (is_lens (w_s (b_w b))) (is_codes (w_s (b_w b)))
                  (is_work (w_s (b_w b))) G10 G11 G12 G13 G14 G15 F2 G1 GRET Gpb CS1 CS2 CS3
                  ltac:(right; exact (bx_o_S v C)) (bm_map_S _ _ _ _ HM)
                  ltac:(intros x Hx; apply (bm_rod _ _ _ _ HM); unfold ROD6a_LO, ROD6a_HI in Hx; unfold RODA_LO, RODA_HI;
                        lia)
                  ltac:(rewrite F4; exact Ctp) Clo Chi CQ3 CSu Map4 Hheap (bm_rt _ _ _ _ HM) (bm_inv _ _ _ _ HM) ZS Stk4
                  Hstw Am_S Am4 Htlb Htle Htdb Htde Clb Cfk CSb CSf Ll Lc Lw Cl Cc Cw C144 Cpb Bl Bc Bw Glo Gloc Gc GL15
                  GtyC GtyD Gbits Gnx Groom (fp_img v RNG FP) FPK Fp4 Fs4 (fp_S v RNG FP)
                  (fp_sh v RNG FP S 7176 ltac:(left; cbn; tauto)) FsT) as P.
    cbv zeta in P.
    destruct P as (R' & M' & MS & R10 & Hret & R2 & Rcl & Cl' & Ct' & Cw' & C144' & Cpb' & Lt' & Lw' & Bt' & Bw' & Hok
                   & HG & HA & FK & Hheap' & Hrt' & Hinv' & ZS' & Stk' & Stw' & Tlb' & Tle' & Tdb' & Tde').
    exists R', M'.
    split; [exact MS|]. split; [exact R10|]. split; [exact Hret|]. split; [exact Rcl|].
    (* r1: the call's effect without ib_live, which fk_keep_out keeps (ib_live lies in fake blocks of LB) *)
    assert (HA' : agree_out (frg_minus (fake_out L) (ib_live v) ++ stk_out CSP ITSTK_a ++ it_areas S pb) M M').
    { intros x Hx. rewrite !in_franges_app in Hx.
      pose proof (bv_unsigned_in_range 64 x) as XR. unfold bv_modulus in XR. change (2 ^ Z.of_N 64) with (2 ^ 64) in XR.
      destruct (in_franges_dec (ib_live v) (bv_unsigned x)) as [HL|HL].
      - rewrite <- (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.Z_to_bv_bv_unsigned x).
        apply FK; [lia| intros Hw; apply Hx; right; right; exact Hw|].
        pose proof (bx_ZP v C) as (CZ1 & CZ2 & CZ3). pose proof (bx_CP v C) as (CC1 & CC2 & CC3).
        pose proof (bx_NF v C) as (CNF1 & CNF2 & CNF3).
        assert (INB : forall a, ABase.in_fake LB a -> ABase.in_block LB a).
        { intros a (cls & A & n & Hin & Ha). exists (ABase.mkABlock (ABase.ABFake cls) A n). split; [exact Hin|].
          cbn. lia. }
        assert (SH : forall P len, 0 <= P -> 0 < len -> (forall a, P <= a < P + len -> ABase.in_fake LB a) ->
                   shadow_of P <= bv_unsigned x < shadow_of P + Z.of_nat (nshz P len) ->
                   exists a', ABase.in_fake LB a' /\ bv_unsigned x = shadow_of a').
        { intros P len P0 L0 HFk Hs. rewrite ShadowSym.shadow_of_div in Hs. change (2 ^ 3) with 8 in Hs.
          unfold nshz in Hs. rewrite !Z.shiftr_div_pow2 in Hs by lia. change (2 ^ 3) with 8 in Hs.
          rewrite Z2Nat.id in Hs by (assert (P / 8 <= (P + len - 1) / 8) by (apply Z.div_le_mono; lia); lia).
          exists (Z.max P (8 * (bv_unsigned x - 2147450880))). split.
          - apply HFk. Z.to_euclidean_division_equations; lia.
          - rewrite ShadowSym.shadow_of_div. change (2 ^ 3) with 8. Z.to_euclidean_division_equations; lia. }
        unfold ib_live in HL. cbn [in_franges] in HL.
        destruct HL as [HL|[HL|[HL|[HL|[HL|[HL|[]]]]]]].
        + left. apply INB, IBL. left. lia.
        + left. apply INB, IBL. right; left. lia.
        + left. apply INB, IBL. right; right. lia.
        + right. apply (SH (bc_NF v + 32) 8); [lia| lia| intros a Ha; apply IBL; left; lia|].
          rewrite (nshz8b (bc_NF v + 32) 8) by (Z.to_euclidean_division_equations; lia). change (8 / 8) with 1. exact HL.
        + right. apply (SH (bc_ZP v) 112); [lia| lia| intros a Ha; apply IBL; right; left; lia| exact HL].
        + right. apply (SH (bc_CP v) 48); [lia| lia| intros a Ha; apply IBL; right; right; lia| exact HL].
      - apply HA. rewrite !in_franges_app. intros [Hin|Hin]; [| exact (Hx (or_intror Hin))].
        apply Hx. left. apply (proj2 (frg_minus_ok _ _ _)). split; [exact Hin| exact HL]. }
    split; [exact (ibmem_itcall v C L DJF b I0 M M' pb _ _ HM Hmode Gpb HA' HG Hinv' Stk' Cl' Ct' Cw' Lt' Lw' Bt' Bw')|].
    split; [constructor; assumption|].
    split; [exact C144'|]. split; [exact Cpb'|]. split; [exact Hok|].
    split.
    - (* the scratch frame *)
      split; [exact HG|].
      intros x Hfk Hfr Hnf Hcs Hcsh HS HZ HCP HW. apply HA. intros Hin.
      apply in_franges_app in Hin. destruct Hin as [Hin|Hin]; [exact (Hfk Hin)|].
      apply in_franges_app in Hin. destruct Hin as [Hin|Hin].
      + pose proof (stk_it_sub v C _ Hin) as H. unfold stk_out in H. cbn [in_franges] in H.
        destruct H as [H|[H|[]]]; [apply Hcs; lia | exact (Hcsh H)].
      + apply HS. unfold it_areas in Hin. cbn [in_franges] in Hin. LiaFastL.lia_fast.
    - (* inflateBack's frame and the state block outside the three areas *)
      intros x Hx Hn. apply HA. intros Hin.
      apply in_franges_app in Hin. destruct Hin as [Hin|Hin].
      + destruct Hx as [Hx|Hx].
        * exact (proj2 DJF FA (sp - FA) ltac:(left; lia) (bv_unsigned x) ltac:(lia) Hin).
        * exact (proj2 DJF S 7176 ltac:(right; left; lia) (bv_unsigned x) ltac:(lia) Hin).
      + apply in_franges_app in Hin. destruct Hin as [Hin|Hin].
        * pose proof (stk_it_sub v C _ Hin) as H. unfold stk_out in H. cbn [in_franges] in H. unfold IB_CSTK in H.
          destruct Hx as [Hx|Hx].
          -- pose proof (bx_d_fC v C) as D. unfold IB_CSTK in D.
             destruct H as [H|[H|[]]]; [lia|].
             exact (no_shadow_in FA (sp - FA) (CSP - 16384) 16384 (bv_unsigned x) Am_F Am_C ltac:(lia) ltac:(lia) H).
          -- destruct H as [H|[H|[]]].
             ++ pose proof (bx_d_sS v C (bv_unsigned x) Hx) as (D1 & _). unfold IB_CSTK in D1. lia.
             ++ exact (no_shadow_in S 7176 (CSP - 16384) 16384 (bv_unsigned x) Am_S Am_C ltac:(lia) ltac:(lia) H).
        * apply Hn. unfold it_areas in Hin. cbn [in_franges] in *. lia.
  Qed.

  (** r1 (                  item 5): the same bridge for HP := itb_mem .. /\ Q, for any Q that inflate_table's
      fk_keep_out keeps (a fact on live blocks of LB and their shadows, outside the three state areas) *)
  Variable Q : (word -> option byte) -> Prop.
  (* r7 (                  , TABS for           's ZIB_A): pb is the state's lenbits or distbits cell, so a Q on cells
     outside the state survives (r1 quantified every pb, which no cell fact can meet) *)
  Hypothesis QK : forall (M M' : word -> option byte) (pb : Z), (pb = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.bc_S v + 136 \/ pb = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.bc_S v + 140) -> Q M ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FrameA.fk_keep_out [(OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.bc_S v + 808, 7144 - 792); (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.bc_S v + 160, 8); (pb, 4)] LB M M' -> Q M'.

  Theorem itcall_ib_of_itableQ : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_TabIa.itcall_ib v (fun M => OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.ItRec6a.itb_mem AHEAPa L RNG st LB (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.bc_CSP v) M /\ Q M) RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FrameA.fake_out L).
  Proof using C FP ITF CST FPK DJF IBL QK.
    unfold itcall_ib.
    intros b I0 M R ty lo codes nx bits pb ra HM HP HF Hmode G10 G11 G12 G13 G14 G15 G1 GRET Gpb C144 Cpb Glo Gloc Gc
           GL15 GtyC GtyD Gbits Gnx Groom.
    cbv zeta.
    destruct HP as [[Hheap Htlb Htle Htdb Htde Hstw] HQ].
    pose proof CST as [Ctp Clo Chi CSu Clb Cfk CSb CSf].
    pose proof HF as (F2 & F8 & F9 & F23 & F3 & F4).
    pose proof (bx_S v C) as (CS1 & CS2 & CS3). pose proof (bx_CSP v C) as (CQ1 & CQ2 & CQ3).
    pose proof (bx_sp v C) as (Csp1 & Csp2 & Csp3 & Csp4).
    pose proof (fa_of_bounds (bc_sp v)) as (Fa1 & Fa2). unfold IB_SAVE in Fa1, Fa2, Csp1.
    pose proof (bx_am v C) as (Am_C & Am_F & Am_N & Am_Z & Am_S & _).
    pose proof (bm_arrs _ _ _ _ HM) as (Ll & Lw & Lc & Cl & Cw & Cc & Bl & Bw & Bc & _ & _).
    pose proof (bm_sh _ _ _ _ HM) as (_ & _ & ZS & _ & _ & _ & _ & _ & _ & _ & _ & _ & Stk).
    pose proof ITSTK_eq as HK.
    unfold IB_CSTK in Am_C, CQ1.
    assert (Hm0 : (CSP - 16384) mod 8 = 0) by (Z.to_euclidean_division_equations; lia).
    assert (Hm4 : (CSP - 4528) mod 8 = 0) by (Z.to_euclidean_division_equations; lia).
    assert (HP0 : 0 <= CSP - 16384) by lia. assert (HP4 : 0 <= CSP - 4528) by lia.
    (* the callees' upper 4528 bytes: their shadow is zero, they are mapped and client memory, and in the footprint *)
    assert (Stk4 : stk_shz0 s6a_segs M CSP ITSTK_a).
    { unfold stk_shz0 in *. rewrite HK. unfold IB_CSTK in Stk.
      pose proof (shz0_split M (CSP - 16384) 1482 566 Hm0 HP0 ltac:(lia) ltac:(lia)) as SPM.
      replace (8 * (1482 + 566)) with 16384 in SPM by lia. replace (8 * 566) with 4528 in SPM by lia.
      replace (CSP - 16384 + 8 * 1482) with (CSP - 4528) in SPM by lia.
      exact (proj2 (proj1 SPM Stk)). }
    assert (Map4 : mapped M (CSP - ITSTK_a) ITSTK_a).
    { apply (mapped_sub M _ _ _ _ (bm_map_cs _ _ _ _ HM)); rewrite HK; unfold IB_CSTK; lia. }
    assert (Am4 : amem_rng (CSP - ITSTK_a) ITSTK_a) by (rewrite HK; unfold amem_rng in *; lia).
    assert (Fp4 : rng RNG (CSP - ITSTK_a) ITSTK_a).
    { apply (rng_sub RNG _ _ _ _ (fp_cstk v RNG FP)); rewrite HK; unfold IB_CSTK; lia. }
    assert (Fs4 : rng RNG (shadow_of (CSP - ITSTK_a)) (Z.of_nat (nshz (CSP - ITSTK_a) ITSTK_a))).
    { pose proof (fp_sh v RNG FP (CSP - IB_CSTK) IB_CSTK ltac:(left; cbn; tauto)) as H.
      unfold IB_CSTK in H. rewrite HK.
      pose proof (nshz8b (CSP - 16384) 16384 HP0 Hm0 ltac:(lia) eq_refl) as N16. change (16384 / 8) with 2048 in N16.
      pose proof (nshz8b (CSP - 4528) 4528 HP4 Hm4 ltac:(lia) eq_refl) as N4. change (4528 / 8) with 566 in N4.
      pose proof (shadow_of_al (CSP - 16384) 1482 Hm0 HP0 ltac:(lia)) as E1.
      replace (CSP - 16384 + 8 * 1482) with (CSP - 4528) in E1 by lia.
      rewrite N16 in H. rewrite N4, E1. apply (rng_sub RNG _ _ _ _ H); lia. }
    assert (FsT : rng RNG (shadow_of AddrAU.d_inflate_table__lbase) (Z.of_nat (nshz AddrAU.d_inflate_table__lbase 352))).
    { pose proof (fp_shimg v RNG FP) as H.
      rewrite (nshz8b AddrAU.img_lo (AddrAU.img_hi - AddrAU.img_lo) ltac:(lia) eq_refl ltac:(lia) eq_refl) in H.
      rewrite (nshz8b AddrAU.d_inflate_table__lbase 352 ltac:(lia) eq_refl ltac:(lia) eq_refl).
      rewrite !ShadowSym.shadow_of_div in *. change (2 ^ 3) with 8 in *.
      apply (rng_sub RNG _ _ _ _ H); Z.to_euclidean_division_equations; lia. }
    pose proof (ITF L RNG st LB M R ty S lo codes nx bits pb CSP ra (is_lens (w_s (b_w b))) (is_codes (w_s (b_w b)))
                  (is_work (w_s (b_w b))) G10 G11 G12 G13 G14 G15 F2 G1 GRET Gpb CS1 CS2 CS3
                  ltac:(right; exact (bx_o_S v C)) (bm_map_S _ _ _ _ HM)
                  ltac:(intros x Hx; apply (bm_rod _ _ _ _ HM); unfold ROD6a_LO, ROD6a_HI in Hx; unfold RODA_LO, RODA_HI;
                        lia)
                  ltac:(rewrite F4; exact Ctp) Clo Chi CQ3 CSu Map4 Hheap (bm_rt _ _ _ _ HM) (bm_inv _ _ _ _ HM) ZS Stk4
                  Hstw Am_S Am4 Htlb Htle Htdb Htde Clb Cfk CSb CSf Ll Lc Lw Cl Cc Cw C144 Cpb Bl Bc Bw Glo Gloc Gc GL15
                  GtyC GtyD Gbits Gnx Groom (fp_img v RNG FP) FPK Fp4 Fs4 (fp_S v RNG FP)
                  (fp_sh v RNG FP S 7176 ltac:(left; cbn; tauto)) FsT) as P.
    cbv zeta in P.
    destruct P as (R' & M' & MS & R10 & Hret & R2 & Rcl & Cl' & Ct' & Cw' & C144' & Cpb' & Lt' & Lw' & Bt' & Bw' & Hok
                   & HG & HA & FK & Hheap' & Hrt' & Hinv' & ZS' & Stk' & Stw' & Tlb' & Tle' & Tdb' & Tde').
    exists R', M'.
    split; [exact MS|]. split; [exact R10|]. split; [exact Hret|]. split; [exact Rcl|].
    (* r1: the call's effect without ib_live, which fk_keep_out keeps (ib_live lies in fake blocks of LB) *)
    assert (HA' : agree_out (frg_minus (fake_out L) (ib_live v) ++ stk_out CSP ITSTK_a ++ it_areas S pb) M M').
    { intros x Hx. rewrite !in_franges_app in Hx.
      pose proof (bv_unsigned_in_range 64 x) as XR. unfold bv_modulus in XR. change (2 ^ Z.of_N 64) with (2 ^ 64) in XR.
      destruct (in_franges_dec (ib_live v) (bv_unsigned x)) as [HL|HL].
      - rewrite <- (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.Z_to_bv_bv_unsigned x).
        apply FK; [lia| intros Hw; apply Hx; right; right; exact Hw|].
        pose proof (bx_ZP v C) as (CZ1 & CZ2 & CZ3). pose proof (bx_CP v C) as (CC1 & CC2 & CC3).
        pose proof (bx_NF v C) as (CNF1 & CNF2 & CNF3).
        assert (INB : forall a, ABase.in_fake LB a -> ABase.in_block LB a).
        { intros a (cls & A & n & Hin & Ha). exists (ABase.mkABlock (ABase.ABFake cls) A n). split; [exact Hin|].
          cbn. lia. }
        assert (SH : forall P len, 0 <= P -> 0 < len -> (forall a, P <= a < P + len -> ABase.in_fake LB a) ->
                   shadow_of P <= bv_unsigned x < shadow_of P + Z.of_nat (nshz P len) ->
                   exists a', ABase.in_fake LB a' /\ bv_unsigned x = shadow_of a').
        { intros P len P0 L0 HFk Hs. rewrite ShadowSym.shadow_of_div in Hs. change (2 ^ 3) with 8 in Hs.
          unfold nshz in Hs. rewrite !Z.shiftr_div_pow2 in Hs by lia. change (2 ^ 3) with 8 in Hs.
          rewrite Z2Nat.id in Hs by (assert (P / 8 <= (P + len - 1) / 8) by (apply Z.div_le_mono; lia); lia).
          exists (Z.max P (8 * (bv_unsigned x - 2147450880))). split.
          - apply HFk. Z.to_euclidean_division_equations; lia.
          - rewrite ShadowSym.shadow_of_div. change (2 ^ 3) with 8. Z.to_euclidean_division_equations; lia. }
        unfold ib_live in HL. cbn [in_franges] in HL.
        destruct HL as [HL|[HL|[HL|[HL|[HL|[HL|[]]]]]]].
        + left. apply INB, IBL. left. lia.
        + left. apply INB, IBL. right; left. lia.
        + left. apply INB, IBL. right; right. lia.
        + right. apply (SH (bc_NF v + 32) 8); [lia| lia| intros a Ha; apply IBL; left; lia|].
          rewrite (nshz8b (bc_NF v + 32) 8) by (Z.to_euclidean_division_equations; lia). change (8 / 8) with 1. exact HL.
        + right. apply (SH (bc_ZP v) 112); [lia| lia| intros a Ha; apply IBL; right; left; lia| exact HL].
        + right. apply (SH (bc_CP v) 48); [lia| lia| intros a Ha; apply IBL; right; right; lia| exact HL].
      - apply HA. rewrite !in_franges_app. intros [Hin|Hin]; [| exact (Hx (or_intror Hin))].
        apply Hx. left. apply (proj2 (frg_minus_ok _ _ _)). split; [exact Hin| exact HL]. }
    split; [exact (ibmem_itcall v C L DJF b I0 M M' pb _ _ HM Hmode Gpb HA' HG Hinv' Stk' Cl' Ct' Cw' Lt' Lw' Bt' Bw')|].
    split; [split; [constructor; assumption| exact (QK M M' pb Gpb HQ FK)]|].
    split; [exact C144'|]. split; [exact Cpb'|]. split; [exact Hok|].
    split.
    - (* the scratch frame *)
      split; [exact HG|].
      intros x Hfk Hfr Hnf Hcs Hcsh HS HZ HCP HW. apply HA. intros Hin.
      apply in_franges_app in Hin. destruct Hin as [Hin|Hin]; [exact (Hfk Hin)|].
      apply in_franges_app in Hin. destruct Hin as [Hin|Hin].
      + pose proof (stk_it_sub v C _ Hin) as H. unfold stk_out in H. cbn [in_franges] in H.
        destruct H as [H|[H|[]]]; [apply Hcs; lia | exact (Hcsh H)].
      + apply HS. unfold it_areas in Hin. cbn [in_franges] in Hin. LiaFastL.lia_fast.
    - (* inflateBack's frame and the state block outside the three areas *)
      intros x Hx Hn. apply HA. intros Hin.
      apply in_franges_app in Hin. destruct Hin as [Hin|Hin].
      + destruct Hx as [Hx|Hx].
        * exact (proj2 DJF FA (sp - FA) ltac:(left; lia) (bv_unsigned x) ltac:(lia) Hin).
        * exact (proj2 DJF S 7176 ltac:(right; left; lia) (bv_unsigned x) ltac:(lia) Hin).
      + apply in_franges_app in Hin. destruct Hin as [Hin|Hin].
        * pose proof (stk_it_sub v C _ Hin) as H. unfold stk_out in H. cbn [in_franges] in H. unfold IB_CSTK in H.
          destruct Hx as [Hx|Hx].
          -- pose proof (bx_d_fC v C) as D. unfold IB_CSTK in D.
             destruct H as [H|[H|[]]]; [lia|].
             exact (no_shadow_in FA (sp - FA) (CSP - 16384) 16384 (bv_unsigned x) Am_F Am_C ltac:(lia) ltac:(lia) H).
          -- destruct H as [H|[H|[]]].
             ++ pose proof (bx_d_sS v C (bv_unsigned x) Hx) as (D1 & _). unfold IB_CSTK in D1. lia.
             ++ exact (no_shadow_in S 7176 (CSP - 16384) 16384 (bv_unsigned x) Am_S Am_C ltac:(lia) ltac:(lia) H).
        * apply Hn. unfold it_areas in Hin. cbn [in_franges] in *. lia.
  Qed.
End BrT.

(** HP_mf for the record's memory part: ib_mframe keeps it. The heap through aheap_frame_a, given that every range
    ib_mframe lets change is a client range of the heap (the whole-call composition's fact); the static tables'
    shadows because no such range holds one of their shadow bytes; the callee stack's shadow writable because
    ib_mframe only grows memory *)
Definition ib_mf_ivls (v : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.ibcv) : list OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.ivl :=
  [(OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.fa_of (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.bc_sp v), OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.bc_sp v); (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.bc_NF v + 32, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.bc_NF v + 40); (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.bc_CSP v - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.IB_CSTK, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.bc_CSP v);
   (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.bc_CSP v - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.IB_CSTK), OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.bc_CSP v - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.IB_CSTK) + Z.of_nat (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.nshz (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.bc_CSP v - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.IB_CSTK) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.IB_CSTK));
   (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.bc_S v, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.bc_S v + 7176); (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.bc_ZP v, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.bc_ZP v + 56); (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.bc_CP v + 12, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.bc_CP v + 36); (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.bc_CP v + 40, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.bc_CP v + 48);
   (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.bc_W v, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.bc_W v + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.bc_WN v)].

Section HPmf.
  Variable v : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.ibcv.
  Hypothesis C : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.ibctx v.
  Variable AHEAPa : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.alayout -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.astate -> list OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablock -> (word -> option byte) -> Prop.
  Variable CI : list (Z * Z).
  Hypothesis HFH : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FrameHeapA.aheap_frame_a AHEAPa CI.
  Variable LB : list OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablock.
  Hypothesis HCL : Forall (fun iv => OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aclient_range CI LB (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.ATOP + 4096) (fst iv) (snd iv - fst iv))
                          (ib_mf_ivls v).
  Local Abbreviation sp := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.bc_sp v). Local Abbreviation ZP := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.bc_ZP v).
  Local Abbreviation S := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.bc_S v). Local Abbreviation CP := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.bc_CP v). Local Abbreviation W := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.bc_W v).
  Local Abbreviation WN := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.bc_WN v). Local Abbreviation NF := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.bc_NF v). Local Abbreviation CSP := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.bc_CSP v).
  Local Abbreviation FA := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.fa_of (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.bc_sp v)).
  Local Abbreviation CS := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.bc_CSP v - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.IB_CSTK).

  (* ib_mframe's ranges as an agree_out list *)
  Definition ib_mf_rngs : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.franges :=
    [(FA, sp - FA); (NF + 32, 8); (CS, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.IB_CSTK); (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of CS, Z.of_nat (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.nshz CS OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.IB_CSTK)); (S, 7176); (ZP, 56);
     (CP + 12, 24); (CP + 40, 8); (W, WN)].

  Lemma mf_agree : forall M M', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.ib_mframe v M M' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.agree_out ib_mf_rngs M M'.
  Proof.
    intros M M' [_ E] x Hn. unfold ib_mf_rngs in Hn. cbn [in_franges] in Hn.
    apply E; intros H; apply Hn; lia.
  Qed.

  (* no range ib_mframe lets change holds a shadow byte of the static tables [AddrAU.d_inflate_table__lbase, (AddrAU.d_inflate_table__dext + 0x40)) *)
  Lemma tab_sh_apart : forall P n, AddrAU.d_inflate_table__lbase <= P -> P + n <= (AddrAU.d_inflate_table__dext + 0x40) -> 0 < n ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.disj_franges ib_mf_rngs (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of P) (Z.of_nat (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.nshz P n)).
  Proof.
    intros P n H1 H2 H3 x Hx Hin.
    pose proof (bx_am v C) as (Am_C & Am_F & Am_N & Am_Z & Am_S & Am_P & Am_W & _).
    pose proof (bx_CShi v C) as Chi.
    assert (Hx' : 2147450880 + (addr! (AddrAU.d_inflate_table__lbase / 8)) <= x < 2147450880 + (addr! ((AddrAU.d_inflate_table__dext + 0x40) / 8))).
    { rewrite ShadowSym.shadow_of_div in Hx. unfold nshz in Hx. rewrite !Z.shiftr_div_pow2 in Hx by lia.
      change (2 ^ 3) with 8 in Hx. rewrite Z2Nat.id in Hx by (Z.to_euclidean_division_equations; lia).
      Z.to_euclidean_division_equations; lia. }
    unfold ib_mf_rngs in Hin. cbn [in_franges] in Hin.
    assert (ShC : 2147450880 + (addr! ((AddrAU.d_inflate_table__dext + 0x40) / 8)) <= shadow_of CS).
    { rewrite ShadowSym.shadow_of_div. change (2 ^ 3) with 8. unfold HIGHMEM_LO in Chi.
      Z.to_euclidean_division_equations; lia. }
    unfold amem_rng, SHB, HIGHMEM_LO, IB_NFR in *. destruct Hin as [H|[H|[H|[H|[H|[H|[H|[H|[H|[]]]]]]]]]]; lia.
  Qed.

  Lemma itb_mem_mf : forall L RNG st M M', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.ItRec6a.itb_mem AHEAPa L RNG st LB (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.bc_CSP v) M -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.ib_mframe v M M' ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.ItRec6a.itb_mem AHEAPa L RNG st LB (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.bc_CSP v) M'.
  Proof.
    intros L RNG st M M' [Hh T1 T2 T3 T4 Sw] MF.
    pose proof (mf_agree M M' MF) as HA. destruct MF as [G E].
    constructor.
    - apply (HFH L RNG st LB M M' (ib_mf_ivls v) Hh); [| | exact HCL].
      + intros x Hout. unfold ib_mf_ivls in Hout. cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.outside] in Hout.
        apply E; tauto.
      + intros x Hx. exact (wview_grows s6a_segs M M' x G Hx).
    - exact (shz_agree s6a_segs _ M M' AddrAU.d_inflate_table__lbase 62 ltac:(lia) ltac:(lia) HA
               (tab_sh_apart AddrAU.d_inflate_table__lbase 62 ltac:(lia) ltac:(lia) ltac:(lia)) T1).
    - exact (shz_agree s6a_segs _ M M' AddrAU.d_inflate_table__lext 62 ltac:(lia) ltac:(lia) HA
               (tab_sh_apart AddrAU.d_inflate_table__lext 62 ltac:(lia) ltac:(lia) ltac:(lia)) T2).
    - exact (shz0_agree s6a_segs _ M M' AddrAU.d_inflate_table__dbase 64 HA (tab_sh_apart AddrAU.d_inflate_table__dbase 64 ltac:(lia) ltac:(lia) ltac:(lia)) T3).
    - exact (shz0_agree s6a_segs _ M M' AddrAU.d_inflate_table__dext 64 HA (tab_sh_apart AddrAU.d_inflate_table__dext 64 ltac:(lia) ltac:(lia) ltac:(lia)) T4).
    - unfold stk_shw, shw, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wr_at in *. destruct Sw as (A1 & A2 & A3).
      split; [exact A1|]. split; [exact A2|]. intros i Hi. exact (wview_grows s6a_segs M M' _ G (A3 i Hi)).
  Qed.
End HPmf.
End FXG.
