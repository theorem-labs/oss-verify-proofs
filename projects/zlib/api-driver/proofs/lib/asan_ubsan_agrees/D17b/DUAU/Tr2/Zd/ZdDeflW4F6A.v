(*            (shared C5               , rules                ):                               ,                 11-15 text                                (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*          (               ),           ,             helper (                                  ; owner          ;
                          row Zd/ZdDeflW4 + star, the 7 W4 texts): the WRITER of this AU text. Both route, bundle
                            
   (          b06fdb61): port_r4 +             of the       11-15 Both source 2e0b2b99d6a4f702158ca7d5e2aca8dd (guard 0), retarget_r5
   +              SPEED edition carried from the placed ASan r2 twin                                                                (3-way merge over the
           template                                 , my copies of          's p1carry tools): carried: hkGA6_of's literal-free shadow_of AddrAU.img_hi (the port's 11-15 numeral failed on AU).
   Closed arity: 1 Section lemmas carry `Proof using <list>`, each list = the lemma's used Section variables in the Both port + its numeral fixes alone (Set Suggest Proof Using,            ), so the closed arity is the Both port's; a kernel compare against that reference (w4/chk/W4K.v: kc_ types + kb_ eq_refl bodies of every name) passes, and its negative control rejects the unpinned carry. Numeral decisions (decscan r17 0 after the carry): none.
   Statements: the Both port's (paths / names / AddrAU forms only). *)
(*                             (      ): over                                                                  3 border Require(s) re-pointed at the twin's D17b/ texts, 4 line(s) changed; nothing else differs *)
(*         both twin of                      (template md5         ); made by                        ; then edited by hand *)
(*              (deflate_hkGA r2,       's arm 10,           ): deflate_hkGA's flush-6 case. deflate() checks the
   flush before anything (unsigned `flush > Z_BLOCK`) and returns Z_STREAM_ERROR, having written only its 256-byte
   frame (ZdDeflZtA.adz_badflushA). The model returns the state with the call's stream (gm_f6). The post follows
   ZdParamsA14's bad-argument branch: the twin across the frame write (srep_keepA), the cursors and the output buffer
   transported, the tables' shadows and the heap kept. The statement is deflate_hkGA r2's text with
   `flush = Z_TREES`, generated from ZdDeflW4A by                    NEW. *)
(* Modified by Theorem Labs, 2026-12. Share the stream output conditions. *)
From OSSVerify.Proofs.zlib.api_driver.lib.Contracts.Stream Require Result.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState Deflate.
Import -(notations) ZIface DeflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanCtrl Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AMalloc_iface. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AFake_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import RTlsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ShadowWrA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ZRepA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ZtRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require RtCellsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require FrameA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DeflPremA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require TreesApiF6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AUB21 Require Ck6aStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require LibRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdRepA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdDeflRepA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdStmtA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require ZArmsD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ArmStmtA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import MemRel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require ZSLayout DSLayout.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require GzHeader DeflateGz RefDeflatePost DeflateHdrpDef.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S Require DeflSlow6_1_free DeflBlkApi6_free.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DS6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DKBase6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DeflBlkApi6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DeflKit6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DeflKitA6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DeflKitF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DeflBlkApiF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DeflApiF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require BtFrameFk6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require CalleeF6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require ZdDeqU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc Require ZcDeflStmtA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require PropExec.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require SymEx2Expr SymEx2Tac.
Import ListNotations.
Open Scope Z_scope.

Module OP := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.

Local Notation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation ablock := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablock.
#[local] Abbreviation alayout := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.alayout.
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
Local Notation wz z := (Z_to_bv 64 z).
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdDeflZtA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdDeflW4KeepA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdDeflW4PreA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdDeflW4KitA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require A_ckitF. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdDeflW4A.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdLiftKitA.   (*         the general lemmas of the setdict lift texts *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdLiftKit2A.   (*         the general lemmas of the setdict lift texts *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc Require ZcC2KeepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_u32.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require ZdTwinU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require ZdModelU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require ZdParamsModelU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require ZdHdrpU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require ZdRdiDefU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require ZdRdiDeflU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require NoteKitA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

(** the model at flush 6: deflate()'s first check returns Z_STREAM_ERROR, the state holding the call's stream *)
Lemma gm_f6 : forall gzh ds zc, DeflateGz.deflate_gm gzh ds zc Z_TREES
  = (set_strm ds (cstrm_of_call zc), zret_of_cs (cstrm_of_call zc) Z_STREAM_ERROR).
Proof.
  intros gzh ds zc. unfold DeflateGz.deflate_gm, DeflateGz.deflate_core_g. cbv zeta.
  replace (Z_BLOCK <? Z_TREES) with true by reflexivity. rewrite orb_true_r. reflexivity.
Qed.

Lemma zs_call : forall inb oc z, zstrm_of_cs (cstrm_of_call (mkZCall inb oc z)) = z.
Proof. intros inb oc z. destruct z. reflexivity. Qed.

(** ZdParamsA10.dcfg_munchA, word for word (zd/pa is not laid) *)
Lemma dcfg_munchF6 : forall {rc : runConstT} (m m' : mem) W, DeflPremA.dcfg_okA m -> munch W m m' ->
  (forall x, 0 <= x < AddrAU.img_hi -> outside W x) -> (forall x, SHB <= x < HIGHMEM_LO -> outside W x) ->
  DeflPremA.dcfg_okA m'.
Proof.
  intros rc m m' W (RR & SZC) MU LOW BAND. split.
  - intros i Hi. unfold ABase.ARELRO_LO, ABase.ARELRO_HI in Hi.
    rewrite (MU (Mem.wa i)); [exact (RR i ltac:(unfold ABase.ARELRO_LO, ABase.ARELRO_HI; clear - Hi; lia))|].
    rewrite Mem.wa_unsigned by (clear - Hi; lia). apply LOW. clear - Hi. lia.
  - unfold DeflPremA.CFG_TBL_A in *.
    exact (A_u32.shz0_munch psegs W m m' AddrAU.d_configuration_table 160 ltac:(vm_compute; discriminate)
             ltac:(vm_compute; discriminate) ltac:(clear; lia) BAND SZC MU).
Qed.

(** ZdRdiProjU.byx_U for the table's ASan representation: a header's extra field is bytes *)
Lemma byx_A : forall (m : mem) (t : DslZlib.zt) LA HA g, ZtRepA.trepA m t LA HA ->
  Forall (fun b => 0 <= b < 256)
    (match GzHeader.gzh_extra (DslZlib.hd_lookup (DslZlib.zt_heads t) g) with Some l => l | None => [] end).
Proof.
  intros m t LA HA g (_ & _ & HR & _). revert HR. generalize (DslZlib.zt_heads t) as l.
  induction l as [| [i h] r IH]; intros HR; cbn [DslZlib.hd_lookup].
  - cbn. constructor.
  - apply Forall_cons_iff in HR as (Hx & Hr). destruct (i =? g).
    + cbn [ZtRepA.head_repA] in Hx. destruct Hx as (_ & _ & OB & _ & _). unfold ZtRepA.obuf_cellsA in OB.
      destruct (GzHeader.gzh_extra h) as [l|]; [destruct OB as (p & _ & _ & _ & _ & _ & _ & FB); exact FB | constructor].
    + exact (IH Hr).
Qed.

(** a write confined to one interval above the image that keeps writability keeps every mapped byte mapped *)
Lemma grows_frame : forall (m m' : mem) a b, munch [(a, b)] m m' -> wmono psegs m m' -> AddrAU.img_hi <= a ->
  forall x : word, m x <> None -> m' x <> None.
Proof.
  intros m m' a b MU WM HA x Hx.
  destruct (Z_lt_le_dec (bv_unsigned x) a) as [L1|L1].
  - rewrite (MU x ltac:(cbn [outside]; split; [lia | exact I])). exact Hx.
  - destruct (Z_lt_le_dec (bv_unsigned x) b) as [L2|L2].
    + pose proof (WM x) as W. rewrite !ref_wview_overlay in W by lia. exact (W Hx).
    + rewrite (MU x ltac:(cbn [outside]; split; [lia | exact I])). exact Hx.
Qed.

(** ZdParamsA14's CB_joinA / CB0_consA, word for word *)
Lemma CB_joinF6 : forall (m : mem) a n1 n2 l1 l2,
  rw_cells psegs m a [CB n1 l1] -> rw_cells psegs m (a + Z.of_nat n1) [CB n2 l2] -> rw_cells psegs m a [CB n1 l1; CB n2 l2].
Proof.
  intros m a n1 n2 l1 l2 ((WF1 & B1) & W1) ((WF2 & B2) & W2).
  cbn [cells_wf cell_wf cells_bytes cbytes cells_size csize] in WF1, B1, W1, WF2, B2, W2.
  rewrite app_nil_r in B1, B2. rewrite Nat.add_0_r in W1, W2. destruct WF1 as (L1 & _). destruct WF2 as (L2 & _).
  split; [split|].
  - cbn [cells_wf cell_wf]. split; [exact L1|]. split; [exact L2 | exact I].
  - cbn [cells_bytes cbytes]. rewrite app_nil_r. apply (proj2 (bytes_at_app psegs m a _ _)). rewrite L1. split; assumption.
  - cbn [cells_size csize]. rewrite Nat.add_0_r. pose proof W1 as (A0 & A1 & WA1). pose proof W2 as (B0 & B1' & WB2).
    split; [lia|]. split; [lia|]. intros i Hi.
    destruct (Z_lt_ge_dec i (Z.of_nat n1)) as [Hl|Hg]; [apply WA1; lia|].
    replace (a + i) with (a + Z.of_nat n1 + (i - Z.of_nat n1)) by lia. apply WB2. lia.
Qed.

Lemma CB0_consF6 : forall (m : mem) a n l, rw_cells psegs m a [CB n l] -> rw_cells psegs m a [CB 0 []; CB n l].
Proof.
  intros m a n l H. apply CB_joinF6; [| rewrite Z.add_0_r; exact H].
  pose proof H as ((_ & B) & W). pose proof W as (W0 & W1 & _).
  split; [split|].
  - cbn. split; [reflexivity | exact I].
  - cbn [cells_bytes cbytes]. split; [lia|]. split; [cbn; lia|]. intros i Hi. cbn in Hi. lia.
  - cbn [cells_size csize]. split; [lia|]. split; [cbn in *; lia|]. intros i Hi. cbn in Hi. lia.
Qed.

Section F6.
  Context {rc : runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Local Notation AHEAPa := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AHEAP AI).

  (** deflate_hkGA r2 at flush = Z_TREES *)
  Lemma hkGA6_of : forall hk : ZRepA.hook_kindA,
    0 < ZRepA.hka_za hk < 2^64 -> 0 < ZRepA.hka_zf hk < 2^64 -> 0 <= ZRepA.hka_hdr hk ->
    forall (L : alayout) (RNG : footprint) (st : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.astate) (LBk : list ablock) (m : mem)
           (BL : N -> option ablk3) (HA : Z -> option Z) (t : zt) (LA : list ablk3) (gzh : GzHeader.gz_header)
           (FR : bvmap 5 word) (fc : bv 32)
           (ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (lo pv flush inp outp out_cap : Z) (inb : list Z) (z : zstrm) (ds : deflate_state) (junk : list byte),
      ZdRepA.srep_defA_hz (ZRepA.hka_za hk) (ZRepA.hka_zf hk) (ZRepA.hka_hdr hk) m BL HA pv z ds ->
      (* the header record *)
      gzh = hd_lookup (zt_heads t) (ds_gzhead ds) -> ZtRepA.trepA m t LA HA ->
      (forall m' : mem, munch (ZdStmtA.strm_ivlsA BL pv ds ++ [(outp - 1, outp + out_cap); (lo, bv_unsigned sp)]) m m' ->
         wmono psegs m m' -> ZtRepA.trepA m' t LA HA) ->
      DeflateHdrpDef.HDRP gzh ds ->
      (ds_gzhead ds <> 0 ->
         In (ds_gzhead ds) (map fst (zt_heads t))
         /\ (forall l, GzHeader.gzh_name gzh = Some l -> In 0 l) /\ (forall l, GzHeader.gzh_comment gzh = Some l -> In 0 l)
         /\ (forall l, GzHeader.gzh_extra gzh = Some l -> Z.land (GzHeader.gzh_extra_len gzh) 65535 <= zlength l)) ->
      (forall blk, In blk LA -> ZdStmtA.slice_okA RNG m (snd (fst blk)) (snd blk)) ->
      (forall blk, In blk LA -> In (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.to_ablock blk) LBk) ->
      Forall (fun blk => snd (fst blk) + snd blk <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_fake L
                         \/ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_fake L + AFake_iface.FAKESZ <= snd (fst blk))
             LA ->
      (* the stream, the heap, the stack: deflate_hkA1's *)
      (forall b blk, In b (LibRepA.def_blksA ds) -> BL b = Some blk ->
         In (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.to_ablock blk) LBk) ->
      (exists b, In b LBk /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr b <= pv
                 /\ pv + 112 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr b
                              + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size b) ->
      AHEAPa L RNG st LBk m ->
      (* r2 (unit-d's              lz_live's last conjunct; the arm has it, NoteKitA.lb_ablk): every live block in
         the client windows *)
      (forall b, In b LBk -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk
                               (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr b)
                               (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr b
                                + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size b)) ->
      AFake_iface.afake_rng L RNG ->
      amem_rng (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_fake L) AFake_iface.FAKESZ ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_fake L mod 8 = 0 ->
      Mem.mem_inv psegs m -> RtCellsA.rt_cellsA m ->
      stk psegs m lo (bv_unsigned sp) -> ATOP + 4096 <= lo -> lo + ZcDeflStmtA.DEFL_STACK_A <= bv_unsigned sp ->
      bv_unsigned sp <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_top L -> bv_unsigned sp mod 16 = 0 ->
      stk_shz0 psegs m (bv_unsigned sp) ZcDeflStmtA.DEFL_STACK_A ->
      ShadowWrA.stk_shw psegs m (bv_unsigned sp) ZcDeflStmtA.DEFL_STACK_A ->
      tp = wz RATP_A -> bv_unsigned ra mod 2 = 0 -> frm0 fc ->
      TreesApiF6a.trees_tab_shz m -> DeflPremA.dcfg_okA m -> Ck6aStmt.ck_tabs_shz0 m ->
      AddrAU.img_hi <= pv -> pv + 112 <= lo ->
      Forall (fun r => fst r + snd r <= lo \/ bv_unsigned sp <= fst r) (ZcDeflStmtA.strm_rngsA BL pv ds) ->
      (* the cursors and the buffers *)
      ZdDeflRepA.zs_cursorsA m pv inp (zlength inb) outp out_cap ->
      bytes_at psegs m inp (Stdio.to_bytes inb) -> Forall (fun b => 0 <= b < 256) inb -> zlength inb < 2^31 ->
      rw_cells psegs m outp [CB (Z.to_nat out_cap) junk] -> 0 <= out_cap < 2^31 -> 0 <= inp -> 0 < outp ->
      AddrAU.img_hi <= outp -> inp + zlength inb <= 2^47 -> outp + out_cap <= 2^47 ->
      (bv_unsigned sp <= inp - 1 \/ inp + zlength inb <= lo) -> (bv_unsigned sp <= outp - 1 \/ outp + out_cap <= lo) ->
      (forall a, outp - 1 <= a < outp + out_cap ->
         ~ in_franges (ZcDeflStmtA.strm_rngsA BL pv ds) a /\ ~ (inp - 1 <= a < inp + zlength inb)) ->
      (forall a, outp - 1 <= a < outp + out_cap -> ~ in_franges (FrameA.fake_out L) a) ->
      (0 < zlength inb -> ZdStmtA.slice_okA RNG m inp (zlength inb)) -> (0 < out_cap -> ZdStmtA.slice_okA RNG m outp out_cap) ->
      DeflKitA6a.rwin m outp out_cap -> CalleeF6a.win_shad_rng RNG outp out_cap -> rng RNG outp out_cap ->
      (* B: the input NULL and empty, or a buffer with r1's facts *)
      (inp = 0 /\ zlength inb = 0)
      \/ (0 < inp /\ AddrAU.img_hi <= inp - 1
          /\ (forall a, inp - 1 <= a < inp + zlength inb -> ~ in_franges (ZcDeflStmtA.strm_rngsA BL pv ds) a)
          /\ (forall a, inp - 1 <= a < inp + zlength inb -> ~ in_franges (FrameA.fake_out L) a)
          /\ DeflKitA6a.rwin m inp (zlength inb) /\ CalleeF6a.win_shad_rng RNG inp (zlength inb)
          /\ rng RNG inp (zlength inb)) ->
      ZdStmtA.slice_okA RNG m pv 112 ->
      (out_cap = 0 \/ exists b, In b LBk /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr b <= outp
                               /\ outp + out_cap <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr b
                                                    + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size b) ->
      Forall (fun r => fst r + snd r <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_fake L
                       \/ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_fake L + AFake_iface.FAKESZ <= fst r)
             (ZdDeflW4A.blk_rngsA BL ds) ->
      DeflBlkApiF6a.fake_okA L LBk (pv, 112) ->
      rng RNG lo (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_top L - lo) ->
      rng RNG (shadow_of lo) (shadow_of (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_top L) - shadow_of lo) ->
      rng RNG AddrAU.img_lo (AddrAU.img_hi - AddrAU.img_lo) ->
      rng RNG (shadow_of AddrAU.img_lo) (shadow_of AddrAU.img_hi - shadow_of AddrAU.img_lo) ->
      (* hkGA6: flush 6 only *)
      flush = Z_TREES -> ZArmsD.dslp_deflate_bad gzh ds (zlength inb) out_cap flush = false ->
      evtF psegs RNG
        (fun ms' => let '(ds', zr) := DeflateGz.deflate_gm gzh ds (mkZCall inb out_cap z) flush in
           (* r1 (deflateParams' zd_retA keeps F): FR kept, as deflate_hkGA_of's proof already chose it *)
           exists (t0' t1' t2' a1 a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (fc' : bv 32)
                  (m' : mem) (junk' : list byte),
             ms' = MS (mkR ra sp gp tp t0' t1' t2' s0 s1 (wz (zr_rc zr)) a1 a2' a3' a4' a5' a6' a7'
                           s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
                      FR (ret_pc ra) fc' None m' (seg_rom psegs)
             /\ frm0 fc' /\ -2^31 <= zr_rc zr < 2^31
             /\ agree_out (ZcDeflStmtA.strm_rngsA BL pv ds
                             ++ [(outp, out_cap); (bv_unsigned sp - ZcDeflStmtA.DEFL_STACK_A, ZcDeflStmtA.DEFL_STACK_A)]
                           ++ FrameA.fake_out L) m m'
             /\ FrameA.fk_keep_out (ZcDeflStmtA.strm_rngsA BL pv ds ++ [(outp, out_cap)]) LBk m m'
             /\ (forall x : word, m x <> None -> m' x <> None)
             /\ Mem.mem_inv psegs m' /\ RtCellsA.rt_cellsA m' /\ stk psegs m' lo (bv_unsigned sp)
             /\ stk_shz0 psegs m' (bv_unsigned sp) ZcDeflStmtA.DEFL_STACK_A /\ AHEAPa L RNG st LBk m'
             /\ TreesApiF6a.trees_tab_shz m' /\ DeflPremA.dcfg_okA m' /\ Ck6aStmt.ck_tabs_shz0 m'
             /\ ZdRepA.srep_defA_hz (ZRepA.hka_za hk) (ZRepA.hka_zf hk) (ZRepA.hka_hdr hk) m' BL HA pv (zr_strm zr) ds'
             /\ ds_gzhead ds' = ds_gzhead ds
             (* r2 (             ,           FIT       ): the header progress of the result *)
             /\ DeflateHdrpDef.HDRP gzh ds'
             /\ ZdDeflRepA.zs_cursorsA m' pv (inp + zr_consumed zr) (zlength inb - zr_consumed zr)
                  (outp + zlength (zr_output zr)) (out_cap - zlength (zr_output zr))
             /\ Result.prefix (rw_cells psegs) CB Stdio.to_bytes zlength m' outp out_cap (zr_output zr) junk'
             /\ 0 <= zr_consumed zr <= zlength inb /\ zlength (zr_output zr) <= out_cap
             /\ Forall (fun b => 0 <= b < 256) (zr_output zr))
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7
                 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            FR (wz AddrAU.f_deflate) fc None m (seg_rom psegs)).
  Proof using .
    intros hk ZA ZF H0.
    intros L RNG st LBk m BL HA t LA gzh FR fc ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10
           s11 t3 t4 t5 t6 lo pv flush inp outp out_cap inb z ds junk
           SR EGZ TR HF HDP HNUL LSL LLB LFK
           LBK PVB HP LBA AFR FAM FA8 MI RTC STK LOA LOK SPT SP16 SSH SSW ETP RA2 FRM TT DC CKT PVI PVL SAP
           CUR BI BYR IL OUT OC I0 O0 OIMG I47 O47 ISP OSP OAP OFK ISL OSL ORW OWS ORG INB PSL OLV FKB FKV RSTK RSSH
           RIMG RIMS F6 DB.
    subst flush.
    set (za := ZRepA.hka_za hk) in *. set (zf := ZRepA.hka_zf hk) in *. set (hdr := ZRepA.hka_hdr hk) in *.
    unfold ZcDeflStmtA.DEFL_STACK_A in LOK, SSH.
    set (spz := bv_unsigned sp) in *.
    assert (ESP : sp = Z_to_bv 64 spz) by (unfold spz; symmetry; apply Z_to_bv_bv_unsigned).
    rewrite gm_f6. cbv beta iota.
    (* the twin at its witnesses *)
    pose proof SR as SR0. destruct SR0 as (X & DQ & (S & p & gh & SA) & R4).
    pose proof R4 as (_ & (CHK & _) & _).
    pose proof R4 as (R4a & R4b & R4c & RD).
    assert (EST : ds_status X = ds_status ds) by ZdTwinU.deq_eq DQ.
    pose proof (ZdDeflW4KeepA.def_blksA_deqW ds X DQ) as EDB.
    assert (CHKX : Deflate.deflateStateCheck X = false)
      by (unfold Deflate.deflateStateCheck; rewrite EST; exact CHK).
    pose proof (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdModelU.deflateStateCheck_false X) CHKX) as SOK.
    (* the representation's parts *)
    pose proof SA as SA0.
    destruct SA0 as (ZS & PS & S0 & S8 & S13 & GZ & SC & AR & TL & RG & DZ & BY & WA & PA & HD & PB & BLs & WR & AP & DI & SH).
    pose proof ZS as ZS0. destruct ZS0 as (CST & CZA & CZF & _ & _ & _ & _ & _ & _ & _ & TI & TO & _ & DT & PV0 & PV8 & PVH).
    pose proof DI as DI0.
    destruct DI0 as (_ & LVR & BVR & _ & POR & POP & _ & _ & _ & S16 & SIH & S47 & SAM & W16 & WIH & W47 & WAM & P16 & PIH
                     & P47 & PAM & H16 & HIH & H47 & HAM & B16 & BIH & B47 & BAM & STI & STA & _ & _).
    rewrite PS in STI, STA.
    unfold ZdRepA.DS_SIZE_A, DS6a.ds6a_SIZE in S47, SAM.
    pose proof AP as AP0. unfold ZdRepA.dsk_apartA in AP0.
    change ZdRepA.DS_SIZE_A with 5968 in AP0.
    cbn [ZdRepA.all_apartA] in AP0. destruct AP0 as (AV & _).
    apply Forall_cons_iff in AV as [AVS _]. cbn [fst snd] in AVS.
    (* the state's five regions, each on its side of the free stack *)
    pose proof (ZdDeflW4PreA.ds_regionsA za zf hdr m BL HA pv z X S p gh SA H0) as RG5.
    pose proof (ZdDeflW4KitA.rngs_forall _ BL pv ds SAP) as (_ & SBK). cbv beta in SBK.
    assert (SIDE : forall R, In R [(S, ZdRepA.DS_SIZE_A); (DSLayout.p_window p, arr_len (ds_window X));
                    (DSLayout.p_prev p, 2 * arr_len (ds_prev X)); (DSLayout.p_head p, 2 * arr_len (ds_head X));
                    (DSLayout.p_pending_buf p, arr_len (ds_pending_buf X))] ->
                    fst R + snd R <= lo \/ spz <= fst R).
    { intros R HR. destruct (RG5 R HR) as (b & blk & Hb & Eb & B1 & B2 & _).
      rewrite EDB in Hb. pose proof (SBK b blk Hb Eb) as Sb. cbn [fst snd] in Sb. clear - Sb B1 B2. lia. }
    pose proof (SIDE _ (or_introl eq_refl)) as KS.
    pose proof (SIDE _ (or_intror (or_introl eq_refl))) as KW.
    pose proof (SIDE _ (or_intror (or_intror (or_introl eq_refl)))) as KP.
    pose proof (SIDE _ (or_intror (or_intror (or_intror (or_introl eq_refl))))) as KH.
    pose proof (SIDE _ (or_intror (or_intror (or_intror (or_intror (or_introl eq_refl)))))) as KB.
    cbn [fst snd] in KS, KW, KP, KH, KB. change ZdRepA.DS_SIZE_A with 5968 in KS.
    (* the slices *)
    destruct (RG5 (S, ZdRepA.DS_SIZE_A) ltac:(left; reflexivity)) as (bS & blkS & HbS & EbS & _ & _ & GS).
    cbn [fst snd] in GS. change ZdRepA.DS_SIZE_A with 5968 in GS.
    rewrite EDB in HbS.
    pose proof (ZdDeflW4KitA.grant_sliceLB AI L RNG st LBk m hdr BL ds bS S 5968 HP H0 HbS GS LBK) as SLS.
    destruct (ZdLiftKit2A.slice_atA RNG m S 5968 SLS ltac:(clear; lia)) as (_ & _ & RgS & WsS).
    destruct (ZdLiftKit2A.slice_atA RNG m pv 112 PSL ltac:(clear; lia)) as (_ & _ & RgV & WsV).
    destruct WR as (WRS & _ & _ & _ & _ & _).
    change ZdRepA.DS_SIZE_A with 5968 in WRS.
    assert (MSm : MemRel.mapped m S 5968) by (apply ZdDeflRepA.mapped_of_wr_atA; [exact WRS | right; exact SIH]).
    assert (SB0 : 0 <= S /\ S + 5968 <= 2 ^ 47) by (clear - SAM; unfold amem_rng, SHB, HIGHMEM_LO in SAM; lia).
    pose proof (ZdDeflW4PreA.pre_layout AI L RNG st LBk m HP) as (_ & _ & T47 & _).
    pose proof (@RunConst.ATOP_range rc) as AR0. unfold RunConst.ATOP_MIN, RunConst.ATOP_MAX in AR0.
    (* the entry's premises *)
    assert (GEO : ZdDeflZtA.adzA_geo spz lo pv S).
    { unfold ZdDeflZtA.adzA_geo. pose proof STA as STAu.
      unfold amem_rng, SHB in SAM, STAu |- *.
      split; [clear - LOK; lia|]. split; [exact SP16|]. split; [clear - SPT T47; lia|].
      split; [unfold HIGHMEM_LO; clear - LOA LOK AR0; lia|].
      split; [exact PV0|]. split; [exact PV8|]. split; [exact STAu|]. split; [left; exact PVL|].
      split; [exact S0|]. split; [exact S8|]. split; [exact SAM|]. split; [exact KS|].
      split; [clear - AVS; lia|]. split; [exact SIH|]. split; [exact PVI|].
      clear - LOA AR0. lia. }
    assert (FP : ZdDeflZtA.adzA_fp RNG spz pv S).
    { unfold ZdDeflZtA.adzA_fp.
      split; [exact RIMG|].
      split; [apply (rng_sub RNG lo _ (spz - 256) 256 RSTK); [clear - LOK; lia | clear - SPT; lia]|].
      split; [exact RgV|].
      split; [exact (ZdLiftKitA.wsr_shadowA RNG pv 112 WsV ltac:(clear - PV0; lia) PV8 ltac:(clear; lia) eq_refl)|].
      split; [exact RgS|].
      exact (ZdLiftKitA.wsr_shadowA RNG S 5968 WsS ltac:(clear - S0; lia) S8 ltac:(clear; lia) eq_refl). }
    assert (ZSc : rw_cells psegs m (pv + 56) [C8 (Z_to_bv 64 S); C8 (Z_to_bv 64 za); C8 (Z_to_bv 64 zf)]).
    { apply A_ckitF.rw_cons; [exact CST|]. cbn [csize].
      apply A_ckitF.rw_cons; [eapply A_ckitF.rw_at_eq; [| exact CZA]; clear; lia|]. cbn [csize].
      eapply A_ckitF.rw_at_eq; [| exact CZF]; clear; lia. }
    pose proof (DS6a.ds6a_strm _ _ _ _ SC) as C0. pose proof (DS6a.ds6a_status _ _ _ _ SC) as C8s.
    rewrite PS in C0.
    assert (SCc : rw_cells psegs m S [C8 (Z_to_bv 64 pv); C4 (Z_to_bv 64 (ds_status X))]).
    { apply A_ckitF.rw_cons.
      - rewrite <- (Z.add_0_r S) at 1.
        apply A_ckitF.rw_of_cell8; [exact C0 | eapply A_ckitF.mapped_sub'; [exact MSm | clear; lia | clear; lia]
                                  | clear - S0; lia | clear - SB0; lia].
      - cbn [csize]. eapply A_ckitF.rw_at_eq; [| apply A_ckitF.rw_of_cell4;
          [exact C8s | eapply A_ckitF.mapped_sub'; [exact MSm | clear; lia | clear; lia] | clear - S0; lia | clear - SB0; lia]];
          clear; lia. }
    pose proof SH as (SHZ & SHS & _). rewrite PS in SHZ. change ZdRepA.DS_SIZE_A with 5968 in SHS.
    (* r1 (W4b(d), ZdRepA r1): the result's RDI facts, RDI_DEFLATE at flush 6 *)
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdRdiDeflU.rdi_deflate_ok gzh ds z inb out_cap Z_TREES (conj R4a (conj R4b R4c)) RD TI TO DT BYR IL OC
                  ltac:(unfold Z_NO_FLUSH, Z_TREES; clear; lia) DB HDP (fun H => proj2 (HNUL H))
                  ltac:(intros _; rewrite EGZ; exact (byx_A m t LA HA (ds_gzhead ds) TR))) as RDI6.
    rewrite gm_f6 in RDI6. cbn [fst snd zr_strm zret_of_cs] in RDI6. rewrite zs_call in RDI6.
    (* the entry: Z_STREAM_ERROR, only the frame written *)
    match goal with |- evtF _ _ ?Q0 _ => set (QQ := Q0) end. rewrite ESP.
    apply (ZdDeflZtA.adz_badflushA RNG FR fc spz lo pv S QQ m za zf (ds_status X) Z_TREES
             ra gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
             GEO FP STK MI RTC ZSc SCc SHZ SHS ZA ZF SOK ltac:(unfold Z_TREES; clear; lia)
             ltac:(right; unfold Z_TREES; clear; lia)).
    (* both: the walk's post has a6 / a7 fresh too (       's adz_badflushA: y16 / y17) *)
    intros m1 y13 y14 y15 y16 y17 MU1 WM1 MI1 RT1 ST1.
    unfold QQ. cbv beta.
    assert (BAND1 : forall x, SHB <= x < HIGHMEM_LO -> outside [(spz - 256, spz)] x).
    { intros x Hx. cbn [outside]. unfold HIGHMEM_LO in Hx. clear - Hx LOA LOK AR0. split; [lia | exact I]. }
    assert (LOW1 : forall x, 0 <= x < AddrAU.img_hi -> outside [(spz - 256, spz)] x).
    { intros x Hx. cbn [outside]. clear - Hx LOA LOK AR0. split; [lia | exact I]. }
    assert (AG1 : MemRel.agree_out [(spz - 256, 256)] m m1).
    { pose proof (ZdLiftKitA.munch_agreeA _ m m1 MU1) as A. cbn [ZdLiftKitA.fr_of] in A.
      replace (spz - (spz - 256)) with 256 in A by (clear; lia). exact A. }
    assert (IO1 : forall x, SHB <= x < shadow_of AddrAU.img_hi -> ~ MemRel.in_franges [(spz - 256, 256)] x).
    { intros x Hx Hin. cbn [MemRel.in_franges] in Hin.
      (* r2 port: shadow_of img_hi is r2's value (vm_compute), not the 11-15 numeral *)
      let v := eval vm_compute in (shadow_of AddrAU.img_hi) in
      assert (E : shadow_of AddrAU.img_hi = v) by (vm_compute; reflexivity). rewrite E in Hx.
      unfold SHB in Hx. clear - Hx Hin LOA LOK AR0. lia. }
    exists t0, t1, t2, (Z_to_bv 64 Z_TREES), (Z_to_bv 64 pv), y13, y14, y15, y16, y17, t3, t4, t5, t6, fc, m1, junk.
    split; [rewrite ESP; reflexivity|].
    split; [exact FRM|].
    split; [cbn [zr_rc zret_of_cs]; unfold Z_STREAM_ERROR; clear; lia|].
    split.
    { (* only the frame was written *)
      apply (MemRel.agree_out_weaken _ _ m m1 AG1). intros x Hx. cbn [MemRel.in_franges] in Hx.
      destruct Hx as [Hx|[]].
      apply ZdDeflW4KeepA.in_franges_app_intro. right. cbn [app MemRel.in_franges]. right. left.
      unfold ZcDeflStmtA.DEFL_STACK_A. clear - Hx. lia. }
    split.
    { (* the frame lies in no live block and in no fake frame's shadow *)
      intros a Ha NI KB'. apply MU1. rewrite unsigned_lit by exact Ha. cbn [outside]. split; [|exact I].
      intros Hs. exact (ZdDeflW4KeepA.stack_not_kept AI L RNG st LBk m lo spz 256 a HP LOA
                          ltac:(clear - LOK; lia) ltac:(clear - Hs; lia) KB'). }
    split; [exact (grows_frame m m1 (spz - 256) spz MU1 WM1 ltac:(clear - LOA LOK AR0; lia))|].
    split; [exact MI1|]. split; [exact RT1|]. split; [exact ST1|].
    split.
    { unfold stk_shz0 in SSH |- *. unfold ZcDeflStmtA.DEFL_STACK_A.
      exact (A_u32.shz0_munch psegs _ m m1 (spz - 32768) 32768
               ltac:(clear - LOA LOK AR0; lia) ltac:(clear - SPT T47; lia) ltac:(clear; lia) BAND1 SSH MU1). }
    split.
    { apply (AMalloc_iface.AI_frame AI L RNG st LBk m m1 _ HP MU1 WM1).
      unfold AMalloc_iface.aclient_range. apply Forall_cons; [|apply Forall_nil]. cbn [fst snd].
      left. unfold AMalloc_iface.aclient_app_range. left. clear - SPT T47 LOA LOK. split; lia. }
    split; [exact (ZdDeflW4KeepA.trees_tab_agreeW _ m m1 AG1 IO1 TT)|].
    split; [exact (dcfg_munchF6 m m1 _ DC MU1 LOW1 BAND1)|].
    split; [exact (ZcC2KeepA.ck_tabs_agreeA _ m m1 AG1 IO1 CKT)|].
    split.
    { (* the represented stream: the twin across the frame write, the call's stream on both *)
      cbn [zr_strm zret_of_cs]. rewrite zs_call.
      assert (SA1 : ZdRepA.srep_defA_at_hz za zf hdr m1 BL HA pv z X S p gh).
      { apply (ZdLiftKitA.srep_keepA za zf hdr m m1 BL HA pv z X S p gh _ SA MU1 WM1);
          [..| exact (ZdLiftKitA.dsk_shA_munchA m m1 _ X X S p SH MU1 BAND1 DI DZ eq_refl eq_refl eq_refl eq_refl)];
          cbn [disjoint_from];
          first [ (clear - PVL LOK; split; [lia | exact I]) | (clear - KS LOK; split; [lia | exact I])
                | (clear - KW LOK; split; [lia | exact I]) | (clear - KP LOK; split; [lia | exact I])
                | (clear - KH LOK; split; [lia | exact I]) | (clear - KB LOK; split; [lia | exact I]) ]. }
      exists (set_strm X (cstrm_of_call (mkZCall inb out_cap z))).
      split; [exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdParamsModelU.deqs_set_strm ds X _ DQ)|].
      split; [exists S, p, gh; exact SA1|].
      exact (conj R4a (conj R4b (conj R4c RDI6))). }
    split; [reflexivity|].
    split; [exact (ZdHdrpU.HDRP_hpk _ _ ds eq_refl HDP)|].
    cbn [zr_consumed zr_output zret_of_cs].
    replace (cs_next_in (cstrm_of_call (mkZCall inb out_cap z))) with 0 by reflexivity.
    replace (cs_output (cstrm_of_call (mkZCall inb out_cap z))) with (@nil Z) by reflexivity.
    unfold Result.prefix.
    change (zlength (@nil Z)) with 0. change (length (@nil Z)) with 0%nat. rewrite ?Z.add_0_r, ?Z.sub_0_r.
    assert (DJ1 : forall o n, 0 <= o -> o + n <= 112 -> disjoint_from [(spz - 256, spz)] (pv + o) n).
    { intros o n Ho Hn. cbn [disjoint_from]. clear - PVL LOK Ho Hn. split; [lia | exact I]. }
    split.
    { destruct CUR as (C1 & C2 & C3 & C4). split; [|split; [|split]].
      - exact (rw_cells_transport psegs _ m m1 _ _ C1 MU1 WM1 ltac:(cbn [cells_size csize]; apply DJ1; clear; lia)).
      - exact (rw_cells_transport psegs _ m m1 _ _ C2 MU1 WM1 ltac:(cbn [cells_size csize]; apply DJ1; clear; lia)).
      - exact (rw_cells_transport psegs _ m m1 _ _ C3 MU1 WM1 ltac:(cbn [cells_size csize]; apply DJ1; clear; lia)).
      - exact (rw_cells_transport psegs _ m m1 _ _ C4 MU1 WM1 ltac:(cbn [cells_size csize]; apply DJ1; clear; lia)). }
    split.
    { apply CB0_consF6.
      apply (rw_cells_transport psegs _ m m1 _ _ OUT MU1 WM1).
      cbn [disjoint_from cells_size csize]. rewrite Nat.add_0_r, Z2Nat.id by (clear - OC; lia).
      clear - OSP OC LOK. split; [lia | exact I]. }
    split; [split; [clear; lia | apply zlength_nonneg]|].
    split; [clear - OC; lia|].
    constructor.
  Qed.
End F6.
