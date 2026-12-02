(*            (shared C5               , rules                ):                                ,                 11-15 text                                 (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*          (               ),           ,             helper (                                  ; owner          ;
                          row Zd/ZdDeflW4 + star, the 7 W4 texts): the WRITER of this AU text. Both route, bundle
                            
   (          b06fdb61): port_r4 +             of the       11-15 Both source 78308394931ae8afcd3c77ba5d43d088 (guard 0), retarget_r5
   +              SPEED edition carried from the placed ASan r2 twin                                                                 (3-way merge over the
           template                                 , my copies of          's p1carry tools): carried: regs6_facts' direct membership proof (was tauto, 5.0 s u) and pre_dkf's literal-free image-shadow fold (`let a := eval vm_compute in (shadow_of AddrAU.img_lo) ..`: the port's two 11-15 numerals failed on AU); pre_layout's bound is spelled in decimal as the twin does (the same value, the same Z term).
   Closed arity: 18 Section lemmas carry `Proof using <list>`, each list = the lemma's used Section variables in the Both port + its numeral fixes alone (Set Suggest Proof Using,            ), so the closed arity is the Both port's; a kernel compare against that reference (w4/chk/W4K.v: kc_ types + kb_ eq_refl bodies of every name) passes, and its negative control rejects the unpinned carry. Numeral decisions (decscan r17 0 after the carry): pre_layout's 8-digit bound = the fake-stack size (a value, not an image address): stays.
   Statements: the Both port's (paths / names / AddrAU forms only). *)
(* BOTH-image text Both/DUA/Zd/ZdDeflW4PreA.v (b5 (                ), seat of             ,           ), handed in in
                           NOT BUILT when handed in. How it was made, in the words of its draft header:
   DRAFT (b5, seat of             ): a twin by conversion from today's template: Require lines and module paths of bound texts
   made by                     from the ASan template: Require lines, judged literals (            ), call return addresses (            ), line rules.
   pcs LEFT at their ASan value (no pairing yet): none *)
(* reloc14 f681ca9db205ba6d32b69f0e97e08f5e *)
(*              (W4a, ASan deflate() at the stream, the run's premises,           ): deflate_run6agF r4's premises
   at the run state X0 = set_strm ds' (cstrm_of_call (mkZCall inb out_cap z)) and the pointer record zp_ofB, from
   deflate_hkA r1's premises (ZdDeflW4A.deflate_hkA1) at the twin ds' (srep_defA_at_hz at gzhead 0) and the per-call
   model facts' DWF. The stack window is DEFL_STACK_A below sp; the ROM predicate is the memory invariant
   (ZdLiftKit2A.ROMA).
   r1 (the header form, on unit-d's B: the kit's input rows under 0 < len): the input is NULL and empty or a buffer
   with deflate_hkA1's facts (INB); the output above the image (img_hi <= outp; r0: img_hi <= outp - 1). NEW. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface DeflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Mem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.   (* qualified only *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require MemRel DSLayout ZSLayout FillWinMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AMalloc_iface. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AFake_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ZRepA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ShadowWrA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require RTlsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require LibRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdRepA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdStmtA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdDeflRepA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdRepLawsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdDeflW4A. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdDeflW4KitA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdLiftKit2A.   (*         the general lemmas of the setdict lift texts *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc Require ZcDeflStmtA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ArmStmtA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S Require DS6 DeflSlow6_1_free DeflBlkApi6_free.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DS6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DKBase6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DeflBlkApi6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DeflKit6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DeflKitA6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DeflKitF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DeflBlkApiF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DeflApiF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DeflPremA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require TreesApiF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require RtCellsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require CalleeF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require FrameA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AUB21 Require Ck6aStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Hoare.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation K := ZcDeflStmtA.DEFL_STACK_A.
Local Notation ablk3 := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr * Z * Z)%type.

(** two ranges apart from a pointwise fact over both bases' predecessors (either may be empty) *)
Lemma apart_below2A : forall a n b k, 0 <= n -> 0 <= k ->
  (forall x, a - 1 <= x < a + n -> b - 1 <= x < b + k -> False) -> FillWinMem.apart (a, n) (b, k).
Proof.
  intros a n b k Hn Hk H. unfold FillWinMem.apart. cbn [fst snd].
  destruct (Z_le_gt_dec (a + n) b) as [E|E]; [left; exact E|].
  destruct (Z_le_gt_dec (b + k) a) as [E'|E']; [right; exact E'|].
  exfalso. apply (H (Z.max a b - 1)); lia.
Qed.

(** a range apart from the fake region, from a pointwise fact over its base's predecessor (it may be empty) *)
Lemma apart_fake_of : forall L a n, 0 <= n ->
  (forall x, a - 1 <= x < a + n -> ~ MemRel.in_franges (FrameA.fake_out L) x) ->
  a + n <= ABase.al_fake L \/ ABase.al_fake L + AFake_iface.FAKESZ <= a.
Proof.
  intros L a n Hn H.
  pose proof (ZdDeflRepA.apart_belowA (ABase.al_fake L) AFake_iface.FAKESZ a n
                ltac:(unfold AFake_iface.FAKESZ; lia) Hn) as A.
  unfold FillWinMem.apart in A. cbn [fst snd] in A.
  assert (P : FillWinMem.apart (ABase.al_fake L, AFake_iface.FAKESZ) (a, n)).
  { apply A. intros x Hx Hy. apply (H x Hy). unfold FrameA.fake_out. cbn [MemRel.in_franges]. left. exact Hx. }
  unfold FillWinMem.apart in P. cbn [fst snd] in P. lia.
Qed.

Section Pre.
Context {rc : runConstT}.
Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AMallocIface.
Local Notation AHEAPa := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AHEAP AI).

(** the twin's regions: each of the five ranges of the state lies in its block's entry, which is in strm_rngsA *)
Lemma ds_regionsA : forall za zf hdr (m : mem) (BL : N -> option ablk3) HA pv z ds S p gh,
  ZdRepA.srep_defA_at_hz za zf hdr m BL HA pv z ds S p gh -> 0 <= hdr ->
  forall R, In R [(S, ZdRepA.DS_SIZE_A); (DSLayout.p_window p, arr_len (ds_window ds));
                  (DSLayout.p_prev p, 2 * arr_len (ds_prev ds)); (DSLayout.p_head p, 2 * arr_len (ds_head ds));
                  (DSLayout.p_pending_buf p, arr_len (ds_pending_buf ds))] ->
  exists b blk, In b (LibRepA.def_blksA ds) /\ BL b = Some blk
                /\ snd (fst blk) <= fst R /\ fst R + snd R <= snd (fst blk) + snd blk
                /\ ZRepA.grant_atA hdr BL b (fst R) (snd R).
Proof using .
  intros za zf hdr m BL HA pv z ds S p gh SA H0 R HR.
  pose proof SA as SA0.
  destruct SA0 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & BLK & _).
  destruct BLK as (GS & (bw & EBW & GW) & (bp & EBP & GP) & (bh & EBH & GH) & (bb & EBB & GB) & _).
  pose proof (ZdRepLawsA.in_def_blks ds) as (IS & IW & IP & IH & IB).
  specialize (IW bw EBW). specialize (IP bp EBP). specialize (IH bh EBH). specialize (IB bb EBB).
  cbn [In] in HR.
  destruct HR as [E|[E|[E|[E|[E|[]]]]]]; subst R; cbn [fst snd];
    [ exists (ds_self_blk ds) | exists bw | exists bp | exists bh | exists bb ];
    match goal with G : ZRepA.grant_atA hdr BL ?b ?ptr ?n |- exists blk, In ?b _ /\ _ =>
      destruct (ZdDeflW4KitA.grant_blkA hdr BL b ptr n H0 G) as (blk & Eb & L1 & L2);
      exists blk; split; [assumption |]; split; [exact Eb |]; split; [exact L1 |]; split; [exact L2 | exact G]
    end.
Qed.

(** * deflate_run6agF's premises that read the representation *)
Definition RUNPRE (RNG : footprint) (L : ABase.alayout) (LBk : list ABase.ablock) (m : mem) (S : Z)
    (p : DSLayout.ds_ptrs) (zp : ZSLayout.zs_ptrs) (X0 : deflate_state) (flush : Z) (ra : word) (sp : Z) : Prop :=
  DeflKitA6a.DKHA ZdLiftKit2A.ROMA m S p zp X0 flush ra sp K 0
  /\ DeflKitF6a.DKF RNG K S sp p zp X0
  /\ DeflApiF6a.DPTRSA S p zp
  /\ DeflBlkApiF6a.lz_apart_fake L LBk S p zp X0
  /\ DeflBlkApiF6a.lz_live LBk S p zp X0
  /\ DeflApiF6a.fakeA S p zp X0 sp K L LBk
  /\ DeflKitA6a.rwin m (DSLayout.p_head p) (2 * ds_hash_size X0)
  /\ DeflKitA6a.rwin m S DSLayout.dsl_SIZE
  /\ rng RNG (shadow_of (sp - K)) (Z.of_nat (nshz (sp - K) K)).

(** ** the premises, as Section hypotheses (w4_pre below closes them) *)
Section PreK.
Variables (za zf hdr : Z) (L : ABase.alayout) (RNG : footprint) (st : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.astate)
          (LBk : list ABase.ablock) (m : mem) (BL : N -> option ablk3) (HA : Z -> option Z) (pv : Z) (z : zstrm)
          (ds : deflate_state) (S : Z) (p : DSLayout.ds_ptrs) (inb : list Z) (inp outp out_cap resv ma flush : Z)
          (ra : word) (lo sp : Z) (junk : list byte) (gh : Z).
Local Notation X0 := (set_strm (set_gzhead ds gh) (cstrm_of_call (mkZCall inb out_cap z))).
Local Notation zpB := (ZdDeflW4A.zp_ofB inp outp resv za zf (zs_msg z) ma).

Hypothesis SA : ZdRepA.srep_defA_at_hz za zf hdr m BL HA pv z ds S p gh.
Hypothesis H0 : 0 <= hdr.
Hypothesis ZA : 0 < za < 2^64.
Hypothesis ZF : 0 < zf < 2^64.
Hypothesis ZT : FillWinMem.zst Segs6a.s6a_segs AddrAU.d_static_l_desc AddrAU.d_static_d_desc AddrAU.d_static_bl_desc m S p
                  (ZdDeflRepA.zp_ofA inp outp resv za zf ma) X0.
Hypothesis EMA : ZdRepA.zmsg_defA (zs_msg z) ma.
Hypothesis WF : DeflSlow6_1_free.DWF X0.
Hypothesis LBK : forall b blk, In b (LibRepA.def_blksA ds) -> BL b = Some blk -> In (ArmStmtA.to_ablock blk) LBk.
Hypothesis PVB : exists b, In b LBk /\ ABase.ab_addr b <= pv /\ pv + 112 <= ABase.ab_addr b + ABase.ab_size b.
Hypothesis HP : AHEAPa L RNG st LBk m.
(* r1 (unit-d's              lz_live's last conjunct): every live block in the client windows *)
Hypothesis LBA : forall b, In b LBk -> ABase.ablk (ABase.ab_addr b) (ABase.ab_addr b + ABase.ab_size b).
Hypothesis FAM : amem_rng (ABase.al_fake L) AFake_iface.FAKESZ.
Hypothesis FA8 : ABase.al_fake L mod 8 = 0.
Hypothesis MI : Mem.mem_inv psegs m.
Hypothesis RTC : RtCellsA.rt_cellsA m.
Hypothesis STK : stk psegs m lo sp.
Hypothesis LO : ATOP + 4096 <= lo.
Hypothesis LOK : lo + K <= sp.
Hypothesis SPT : sp <= ABase.al_top L.
Hypothesis SP16 : sp mod 16 = 0.
Hypothesis SSH : stk_shz0 psegs m sp K.
Hypothesis RA2 : bv_unsigned ra mod 2 = 0.
Hypothesis CKT : Ck6aStmt.ck_tabs_shz0 m.
Hypothesis SAP : Forall (fun r => fst r + snd r <= lo \/ sp <= fst r) (ZcDeflStmtA.strm_rngsA BL pv ds).
Hypothesis OUT : rw_cells psegs m outp [CB (Z.to_nat out_cap) junk].
Hypothesis OC : 0 <= out_cap < 2^31.
Hypothesis I0 : 0 <= inp.
Hypothesis O0 : 0 < outp.
Hypothesis OIMG : AddrAU.img_hi <= outp.
Hypothesis I47 : inp + zlength inb <= 2^47.
Hypothesis O47 : outp + out_cap <= 2^47.
Hypothesis ISP : sp <= inp - 1 \/ inp + zlength inb <= lo.
Hypothesis OSP : sp <= outp - 1 \/ outp + out_cap <= lo.
Hypothesis OAP : forall a, outp - 1 <= a < outp + out_cap ->
  ~ MemRel.in_franges (ZcDeflStmtA.strm_rngsA BL pv ds) a /\ ~ (inp - 1 <= a < inp + zlength inb).
Hypothesis OFK : forall a, outp - 1 <= a < outp + out_cap -> ~ MemRel.in_franges (FrameA.fake_out L) a.
Hypothesis ISL : 0 < zlength inb -> ZdStmtA.slice_okA RNG m inp (zlength inb).
Hypothesis OSL : 0 < out_cap -> ZdStmtA.slice_okA RNG m outp out_cap.
Hypothesis ORW : DeflKitA6a.rwin m outp out_cap.
Hypothesis OWS : CalleeF6a.win_shad_rng RNG outp out_cap.
Hypothesis ORG : rng RNG outp out_cap.
(* B (unit-d       ; the kit's input rows hold under 0 < len): the input is NULL and empty, or a buffer with
   deflate_hkA1's facts *)
Hypothesis INB : (inp = 0 /\ zlength inb = 0)
  \/ (0 < inp /\ AddrAU.img_hi <= inp - 1
      /\ (forall a, inp - 1 <= a < inp + zlength inb -> ~ MemRel.in_franges (ZcDeflStmtA.strm_rngsA BL pv ds) a)
      /\ (forall a, inp - 1 <= a < inp + zlength inb -> ~ MemRel.in_franges (FrameA.fake_out L) a)
      /\ DeflKitA6a.rwin m inp (zlength inb) /\ CalleeF6a.win_shad_rng RNG inp (zlength inb)
      /\ rng RNG inp (zlength inb)).
Hypothesis PSL : ZdStmtA.slice_okA RNG m pv 112.
Hypothesis OLV : out_cap = 0 \/ exists b, In b LBk /\ ABase.ab_addr b <= outp /\ outp + out_cap <= ABase.ab_addr b + ABase.ab_size b.
Hypothesis FKB : Forall (fun r => fst r + snd r <= ABase.al_fake L \/ ABase.al_fake L + AFake_iface.FAKESZ <= fst r)
                        (ZdDeflW4A.blk_rngsA BL ds).
Hypothesis FKV : DeflBlkApiF6a.fake_okA L LBk (pv, 112).
Hypothesis RSTK : rng RNG lo (ABase.al_top L - lo).
Hypothesis RSSH : rng RNG (shadow_of lo) (shadow_of (ABase.al_top L) - shadow_of lo).
Hypothesis RIMG : rng RNG AddrAU.img_lo (AddrAU.img_hi - AddrAU.img_lo).
Hypothesis RIMS : rng RNG (shadow_of AddrAU.img_lo) (shadow_of AddrAU.img_hi - shadow_of AddrAU.img_lo).
Hypothesis FL : 0 <= flush <= 5.

(** the six regions (the state, its four arrays, the z_stream) in the run state's sizes; the first five are the
    state's blocks' *)
Definition regs6 : list (Z * Z) :=
  [(S, 5968); (DSLayout.p_window p, 2 * ds_w_size ds); (DSLayout.p_prev p, 2 * ds_w_size ds);
   (DSLayout.p_head p, 2 * ds_hash_size ds); (DSLayout.p_pending_buf p, ds_lit_bufsize ds * 4); (pv, 112)].
Definition regs5 : list (Z * Z) :=
  [(S, 5968); (DSLayout.p_window p, 2 * ds_w_size ds); (DSLayout.p_prev p, 2 * ds_w_size ds);
   (DSLayout.p_head p, 2 * ds_hash_size ds); (DSLayout.p_pending_buf p, ds_lit_bufsize ds * 4)].

(** a Forall over the blocks' ranges, at one block *)
Lemma blks_forall : forall (P : Z * Z -> Prop), Forall P (ZdDeflW4A.blk_rngsA BL ds) ->
  forall b blk, In b (LibRepA.def_blksA ds) -> BL b = Some blk -> P (snd (fst blk), snd blk).
Proof using .
  intros P H b blk Hb Eb. unfold ZdDeflW4A.blk_rngsA in H. rewrite Forall_forall in H. apply H.
  apply in_flat_map. exists b. split; [exact Hb |]. rewrite Eb. left. reflexivity.
Qed.

(** the five block regions in the size form, as ds_regionsA lists them *)
Lemma regs5_blocks : forall R, In R regs5 ->
  exists b blk, In b (LibRepA.def_blksA ds) /\ BL b = Some blk
                /\ snd (fst blk) <= fst R /\ fst R + snd R <= snd (fst blk) + snd blk
                /\ ZRepA.grant_atA hdr BL b (fst R) (snd R).
Proof using H0 L SA ra rc sp.
  pose proof SA as SA0.
  destruct SA0 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & DZ & _).
  destruct DZ as (_ & _ & _ & _ & _ & _ & _ & _ & _ & LW & LP & LH & LB & _).
  pose proof (ds_regionsA za zf hdr m BL HA pv z ds S p gh SA H0) as RG5.
  intros R HR. unfold regs5 in HR. cbn [In] in HR.
  destruct HR as [E|[E|[E|[E|[E|[]]]]]]; subst R.
  - change (S, 5968) with (S, ZdRepA.DS_SIZE_A). apply RG5. left. reflexivity.
  - rewrite <- LW. apply RG5. right. left. reflexivity.
  - rewrite <- LP. apply RG5. do 2 right. left. reflexivity.
  - rewrite <- LH. apply RG5. do 3 right. left. reflexivity.
  - replace (ds_lit_bufsize ds * 4) with (arr_len (ds_pending_buf ds)) by lia. apply RG5. do 4 right. left. reflexivity.
Qed.

(** each region: a slice of the footprint, inside a live block, on its side of the free stack, inside strm_rngsA *)
Lemma regs6_facts : forall R, In R regs6 ->
  ZdStmtA.slice_okA RNG m (fst R) (snd R)
  /\ (exists b, In b LBk /\ ABase.ab_addr b <= fst R /\ fst R + snd R <= ABase.ab_addr b + ABase.ab_size b)
  /\ (fst R + snd R <= lo \/ sp <= fst R)
  /\ (forall a, fst R <= a < fst R + snd R -> MemRel.in_franges (ZcDeflStmtA.strm_rngsA BL pv ds) a).
Proof using FL H0 HP INB ISP LBK OC OLV OSP PSL PVB SA SAP ZA ZF ra.
  intros R HR. unfold regs6 in HR. cbn [In] in HR.
  destruct HR as [E|[E|[E|[E|[E|[E|[]]]]]]].
  6:{ subst R. pose proof (ZdDeflW4KitA.rngs_forall _ BL pv ds SAP) as (SP0 & _).
      cbn beta in SP0. cbn [fst snd] in SP0 |- *.
      split; [exact PSL|]. split; [exact PVB|]. split; [exact SP0|].
      intros a Ha. exact (ZdDeflW4KitA.in_rngs_pv BL pv ds a Ha). }
  (*       direct membership (was tauto over the 5-way disjunction, 5.0 s u) *)
  all: assert (HR5 : In R regs5) by (subst R; unfold regs5; cbn [In]; repeat first [left; reflexivity | right]).
  all: destruct (regs5_blocks R HR5) as (b & blk & Hb & Eb & L1 & L2 & G).
  all: pose proof (LBK b blk Hb Eb) as IL.
  all: pose proof (ZdDeflW4KitA.rngs_forall _ BL pv ds SAP) as (_ & SB); specialize (SB b blk Hb Eb);
       cbn beta in SB; cbn [fst snd] in SB.
  all: split; [exact (ZdDeflW4KitA.grant_sliceLB AI L RNG st LBk m hdr BL ds b (fst R) (snd R) HP H0 Hb G LBK) |].
  all: split; [exists (ArmStmtA.to_ablock blk); split; [exact IL|];
               cbn [ArmStmtA.to_ablock ABase.ab_addr ABase.ab_size]; lia |].
  all: split; [lia |].
  all: intros a Ha; apply (ZdDeflW4KitA.in_rngs_blk BL pv ds b blk a Hb Eb); lia.
Qed.

(** the five block regions apart from the fake region (F4's blocks' rows) *)
Lemma regs5_fake : forall R, In R regs5 ->
  fst R + snd R <= ABase.al_fake L \/ ABase.al_fake L + AFake_iface.FAKESZ <= fst R.
Proof using FKB H0 SA ra rc sp.
  intros R HR. destruct (regs5_blocks R HR) as (b & blk & Hb & Eb & L1 & L2 & _).
  pose proof (blks_forall _ FKB b blk Hb Eb) as FB. cbn beta in FB. cbn [fst snd] in FB. lia.
Qed.

Ltac in6 := unfold regs6; cbn [In]; repeat first [left; reflexivity | right].
Ltac in5 := unfold regs5; cbn [In]; repeat first [left; reflexivity | right].

(** the sizes and the placement *)
Lemma pre_sizes : 512 <= ds_w_size ds /\ 256 <= ds_hash_size ds /\ 128 <= ds_lit_bufsize ds.
Proof using L SA ra rc sp.
  pose proof SA as SA0. destruct SA0 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & DZ & _).
  destruct DZ as (WB & HB & EWS & _ & EHS & _ & _ & ELB & _).
  split; [rewrite EWS; change 512 with (2 ^ 9); apply Z.pow_le_mono_r; lia|].
  split; [rewrite EHS; change 256 with (2 ^ 8); apply Z.pow_le_mono_r; lia|].
  rewrite ELB; change 128 with (2 ^ 7); apply Z.pow_le_mono_r; lia.
Qed.

Lemma pre_layout : ABase.AIMG_HI <= ABase.al_fake L /\ ABase.al_fake L + 11571200 <= ATOP /\ ABase.al_top L <= 2^47
                   /\ RunConst.ATOP_MIN <= ATOP.
Proof using HP.
  destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_layout AI L RNG st LBk m HP)
    as (_ & _ & T47 & _ & _ & _ & F1 & F2).
  split; [exact F1|]. split; [exact F2|]. split; [exact T47|]. exact (proj1 RunConst.ATOP_range).
Qed.

(** *** ZR6a: zst at zp_ofB, the pending buffer, no output yet *)
Lemma pre_zr : DeflBlkApi6a.ZR6a m S p zpB X0.
Proof using EMA L SA ZT ra rc sp.
  pose proof SA as SA0. destruct SA0 as (_ & _ & _ & _ & _ & _ & _ & AR & TL & _ & _ & _ & _ & _ & _ & BA & _).
  destruct ZT as (SC & WA & PA & HD & ZL & ZI).
  unfold DeflBlkApi6a.ZR6a.
  split; [exact SC|]. split; [exact AR|]. split; [exact TL|].
  split; [exact WA|]. split; [exact PA|]. split; [exact HD|]. split; [exact BA|].
  split; [exact (ZdDeflW4A.zsl_scalars_AB _ m _ inp outp resv za zf ma S (ds_strm X0) (ZdDeflW4A.zmsg_map_bytes (zs_msg z) ma EMA) ZL)|].
  split; [exact (ZdDeflW4A.zsl_input_AB _ m inp outp resv za zf ma _ _ _ ZI)|].
  unfold DeflBlkApi6a.zsl_outA6a. cbn [ds_strm set_strm set_gzhead cstrm_of_call cs_out_rev length Z.of_nat]. intros j Hj. lia.
Qed.

(** *** ZRH6a (each lia over a cleared context: the section's disjunctions would blow lia up) *)
Lemma pre_zrh : DeflBlkApi6a.ZRH6a K m S sp p zpB X0.
Proof using FL H0 HP I0 I47 INB ISP LBK LO LOK MI O0 O47 OAP OC OIMG OLV ORW OSP OUT PSL PVB SA SAP SPT STK ZA ZF ra.
  pose proof pre_sizes as (WS9 & HS8 & LB7). pose proof pre_layout as (_ & FT & T47 & AMIN).
  unfold ATOP_MIN in AMIN.
  pose proof LOK as LOK'. unfold ZcDeflStmtA.DEFL_STACK_A in LOK'.
  pose proof (zlength_nonneg inb) as LEN0.
  pose proof SA as SA0.
  destruct SA0 as (ZS & PS & S0 & S8 & _ & _ & _ & _ & _ & _ & DZ & _ & _ & _ & _ & _ & _ & WR & AP & DI & _).
  destruct ZS as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & PV0 & PV8 & _).
  destruct DZ as (_ & _ & _ & _ & _ & _ & _ & _ & _ & LW & LP & LH & LB & _).
  destruct DI as (_ & _ & _ & _ & _ & _ & _ & _ & _ & S16 & SIH & S47 & SAM & W16 & WIH & W47 & WAM & P16 & PIH & P47 & PAM
                  & H16 & HIH & H47 & HAM & B16 & BIH & B47 & BAM & STI & STA & _ & _).
  destruct WR as (WRS & WRW & WRP & WRH & WRB & WRZ).
  unfold ZdRepA.dsk_apartA in AP.
  rewrite LW in WRW, W47, WAM, AP. rewrite LP in WRP, P47, PAM, AP. rewrite LH in WRH, H47, HAM, AP.
  rewrite LB in WRB, B47, BAM, AP. rewrite PS in WRZ, STI, STA.
  replace (4 * ds_lit_bufsize ds) with (ds_lit_bufsize ds * 4) in WRB, B47, BAM, AP by (clear; lia).
  change ZdRepA.DS_SIZE_A with 5968 in WRS, S47, SAM, AP.
  assert (PV47 : pv + 112 <= 2^47) by (clear - STA; unfold amem_rng, SHB in STA; lia).
  (* the regions' facts *)
  pose proof (regs6_facts (S, 5968) ltac:(in6)) as (_ & _ & KS & FS).
  pose proof (regs6_facts (DSLayout.p_window p, 2 * ds_w_size ds) ltac:(in6)) as (_ & _ & KW & FW).
  pose proof (regs6_facts (DSLayout.p_prev p, 2 * ds_w_size ds) ltac:(in6)) as (_ & _ & KP & FP).
  pose proof (regs6_facts (DSLayout.p_head p, 2 * ds_hash_size ds) ltac:(in6)) as (_ & _ & KH & FH).
  pose proof (regs6_facts (DSLayout.p_pending_buf p, ds_lit_bufsize ds * 4) ltac:(in6)) as (_ & _ & KB & FB).
  pose proof (regs6_facts (pv, 112) ltac:(in6)) as (_ & _ & KV & FV).
  cbn [fst snd] in KS, FS, KW, FW, KP, FP, KH, FH, KB, FB, KV, FV.
  (* the stack window against everything *)
  assert (A0S : sp - 32768 + 32768 <= S \/ S + 5968 <= sp - 32768) by (clear - KS LOK'; lia).
  assert (A0W : sp - 32768 + 32768 <= DSLayout.p_window p \/ DSLayout.p_window p + 2 * ds_w_size ds <= sp - 32768)
    by (clear - KW LOK'; lia).
  assert (A0P : sp - 32768 + 32768 <= DSLayout.p_prev p \/ DSLayout.p_prev p + 2 * ds_w_size ds <= sp - 32768)
    by (clear - KP LOK'; lia).
  assert (A0H : sp - 32768 + 32768 <= DSLayout.p_head p \/ DSLayout.p_head p + 2 * ds_hash_size ds <= sp - 32768)
    by (clear - KH LOK'; lia).
  assert (A0B : sp - 32768 + 32768 <= DSLayout.p_pending_buf p
                \/ DSLayout.p_pending_buf p + ds_lit_bufsize ds * 4 <= sp - 32768) by (clear - KB LOK'; lia).
  assert (A0V : sp - 32768 + 32768 <= pv \/ pv + 112 <= sp - 32768) by (clear - KV LOK'; lia).
  assert (A0O : sp - 32768 + 32768 <= outp \/ outp + out_cap <= sp - 32768) by (clear - OSP LOK'; lia).
  assert (A0I : sp - 32768 + 32768 <= inp \/ inp + zlength inb <= sp - 32768) by (clear - ISP LOK'; lia).
  clear KS KW KP KH KB KV.
  (* the regions against the buffers *)
  assert (AXO : forall X n, 0 < n -> (forall a, X <= a < X + n -> MemRel.in_franges (ZcDeflStmtA.strm_rngsA BL pv ds) a) ->
             FillWinMem.apart (X, n) (outp, out_cap)).
  { intros X n Hn HX. apply ZdDeflRepA.apart_belowA; [exact Hn | clear - OC; lia |]. intros x Hx Hy.
    apply (proj1 (OAP x Hy)). exact (HX x Hx). }
  assert (AXI : forall X n, 0 <= X -> 0 < n ->
             (forall a, X <= a < X + n -> MemRel.in_franges (ZcDeflStmtA.strm_rngsA BL pv ds) a) ->
             FillWinMem.apart (X, n) (inp, zlength inb)).
  { intros X n HX0 Hn HX. destruct INB as [(E0 & L0) | (_ & _ & IAP & _)].
    - unfold FillWinMem.apart. cbn [fst snd]. rewrite E0, L0. right. clear - HX0; lia.
    - apply ZdDeflRepA.apart_belowA; [exact Hn | exact LEN0 |]. intros x Hx Hy.
      apply (IAP x Hy). exact (HX x Hx). }
  pose proof (AXO S 5968 ltac:(clear; lia) FS) as ASO.
  pose proof (AXO (DSLayout.p_window p) (2 * ds_w_size ds) ltac:(clear - WS9; lia) FW) as AWO.
  pose proof (AXO (DSLayout.p_prev p) (2 * ds_w_size ds) ltac:(clear - WS9; lia) FP) as APO.
  pose proof (AXO (DSLayout.p_head p) (2 * ds_hash_size ds) ltac:(clear - HS8; lia) FH) as AHO.
  pose proof (AXO (DSLayout.p_pending_buf p) (ds_lit_bufsize ds * 4) ltac:(clear - LB7; lia) FB) as ABO.
  pose proof (AXO pv 112 ltac:(clear; lia) FV) as AVO.
  pose proof (AXI S 5968 ltac:(clear - S0; lia) ltac:(clear; lia) FS) as ASI.
  pose proof (AXI (DSLayout.p_window p) (2 * ds_w_size ds) ltac:(clear - WIH; lia) ltac:(clear - WS9; lia) FW) as AWI.
  pose proof (AXI (DSLayout.p_prev p) (2 * ds_w_size ds) ltac:(clear - PIH; lia) ltac:(clear - WS9; lia) FP) as API.
  pose proof (AXI (DSLayout.p_head p) (2 * ds_hash_size ds) ltac:(clear - HIH; lia) ltac:(clear - HS8; lia) FH) as AHI.
  pose proof (AXI (DSLayout.p_pending_buf p) (ds_lit_bufsize ds * 4) ltac:(clear - BIH; lia) ltac:(clear - LB7; lia) FB)
    as ABI.
  pose proof (AXI pv 112 ltac:(clear - PV0; lia) ltac:(clear; lia) FV) as AVI.
  assert (AOI : FillWinMem.apart (outp, out_cap) (inp, zlength inb)).
  { apply apart_below2A; [clear - OC; lia | exact LEN0 |]. intros x Hx Hy. apply (proj2 (OAP x Hx)). exact Hy. }
  clear AXO AXI FS FW FP FH FB FV.
  unfold FillWinMem.apart in ASO, AWO, APO, AHO, ABO, AVO, ASI, AWI, API, AHI, ABI, AVI, AOI.
  cbn [fst snd] in ASO, AWO, APO, AHO, ABO, AVO, ASI, AWI, API, AHI, ABI, AVI, AOI.
  (* the mapped ranges *)
  pose proof OUT as (_ & WO). cbn [cells_size csize] in WO. rewrite Nat.add_0_r, Z2Nat.id in WO by (clear - OC; lia).
  assert (MF : MemRel.mapped m (sp - K) K)
    by (apply (ZdDeflRepA.mapped_of_stkA m lo sp); [exact STK | clear - LOK; lia | clear; lia | clear - LO AMIN; lia]).
  assert (MS : MemRel.mapped m S 5968) by (apply ZdDeflRepA.mapped_of_wr_atA; [exact WRS | right; clear - SIH; lia]).
  assert (MW : MemRel.mapped m (DSLayout.p_window p) (2 * ds_w_size ds))
    by (apply ZdDeflRepA.mapped_of_wr_atA; [exact WRW | right; clear - WIH; lia]).
  assert (MP : MemRel.mapped m (DSLayout.p_prev p) (2 * ds_w_size ds))
    by (apply ZdDeflRepA.mapped_of_wr_atA; [exact WRP | right; clear - PIH; lia]).
  assert (MH : MemRel.mapped m (DSLayout.p_head p) (2 * ds_hash_size ds))
    by (apply ZdDeflRepA.mapped_of_wr_atA; [exact WRH | right; clear - HIH; lia]).
  assert (MB : MemRel.mapped m (DSLayout.p_pending_buf p) (ds_lit_bufsize ds * 4))
    by (apply ZdDeflRepA.mapped_of_wr_atA; [exact WRB | right; clear - BIH; lia]).
  assert (MV : MemRel.mapped m pv 112) by (apply ZdDeflRepA.mapped_of_wr_atA; [exact WRZ | right; clear - STI; lia]).
  assert (MO : MemRel.mapped m outp out_cap)
    by (apply ZdDeflRepA.mapped_of_wr_atA; [exact WO | right; clear - OIMG; lia]).
  pose proof ORW as (OAM & _).
  assert (IAM' : amem_rng inp (zlength inb)).
  { destruct INB as [(E0 & L0) | (_ & _ & _ & _ & IRW & _)].
    - rewrite E0, L0. clear; unfold amem_rng, SHB; lia.
    - pose proof IRW as (IAM & _). clear - IAM; unfold amem_rng in *; lia. }
  assert (OAM' : amem_rng outp out_cap) by (clear - OAM; unfold amem_rng in *; lia).
  assert (KAM : amem_rng (sp - 32768) 32768)
    by (clear - LOK' LO AMIN SPT T47; unfold amem_rng, HIGHMEM_LO; right; lia).
  constructor.
  all: unfold DeflBlkApi6_free.zr_regions, DeflBlkApi6_free.ZRF, ZcDeflStmtA.DEFL_STACK_A, DS6.ds6_SIZE,
         ZSLayout.zsl_SIZE, ZdDeflW4A.zp_ofB.
  all: cbn [ZSLayout.zp_in ZSLayout.zp_out ds_w_size ds_hash_size ds_lit_bufsize ds_strm set_strm set_gzhead cstrm_of_call
            cs_out_rev cs_avail_out cs_input zc_avail_out zc_input length Z.of_nat Z.add].
  all: rewrite ?arr_len_of_list, ?PS.
  - (* zrh_sp *) clear - LOK' LO AMIN SPT T47; lia.
  - (* zrh_rng *)
    repeat constructor; cbn [fst snd];
      first [ clear - LOK' LO AMIN SPT T47; lia | clear - S0 S47; lia | clear - WIH W47 WS9; lia
            | clear - PIH P47 WS9; lia | clear - HIH H47 HS8; lia | clear - BIH B47 LB7; lia | clear - PV0 PV47; lia
            | clear - O0 O47 OC; lia | clear - I0 I47 LEN0; lia ].
  - (* zrh_in *) clear - I47 LEN0; lia.
  - (* zrh_W *) clear - WIH; lia.
  - (* zrh_HD *) clear - HIH; lia.
  - (* zrh_PV *) clear - PIH; lia.
  - (* zrh_map *)
    apply Forall_cons; [exact MF|]. apply Forall_cons; [exact MS|]. apply Forall_cons; [exact MW|].
    apply Forall_cons; [exact MP|]. apply Forall_cons; [exact MH|]. apply Forall_cons; [exact MB|].
    apply Forall_cons; [exact MV|]. apply Forall_cons; [exact MO|]. apply Forall_nil.
  - (* zrh_apart *)
    cbn [FillWinMem.apart_all FillWinMem.apart_from].
    cbn [ZdRepA.all_apartA] in AP. destruct AP as (AV & AS & AW & AP' & AH & _).
    repeat match goal with H : Forall _ (_ :: _) |- _ => apply Forall_cons_iff in H; destruct H end.
    cbn [fst snd] in *.
    repeat split; unfold FillWinMem.apart; cbn [fst snd]; first [assumption | apply or_comm; assumption].
  - (* zrh_rod *)
    exact (ZdDeflW4KitA.rod_of_invA m MI
             (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_relro AI L RNG st LBk m HP)).
  - (* zrh_img *)
    intros x Hx Hi. unfold DKBase6a.IMG6A_LO, DKBase6a.IMG6A_HI in Hi. cbn [MemRel.in_franges] in Hx.
    destruct Hx as [Hx|[Hx|[Hx|[Hx|[Hx|[Hx|[Hx|[Hx|[]]]]]]]]];
      [ clear - Hx Hi LOK' LO AMIN | clear - Hx Hi SIH | clear - Hx Hi WIH | clear - Hx Hi PIH | clear - Hx Hi HIH
      | clear - Hx Hi BIH | clear - Hx Hi STI | clear - Hx Hi OIMG ]; lia.
  - (* zrh_O *) exact O0.
  - (* zrh_S8 *) exact S8.
  - (* zrh_S1 *) exact S0.
  - (* zrh_strm1 *) exact PV0.
  - (* zrh_strm8 *) exact PV8.
  - (* zrh_HD2 *) clear - H16. apply Z.mod_divide in H16; [|lia]. destruct H16 as [k Hk]. rewrite Hk.
    replace (k * 16) with ((k * 8) * 2) by lia. apply Z_mod_mult.
  - (* zrh_PV2 *) clear - P16. apply Z.mod_divide in P16; [|lia]. destruct P16 as [k Hk]. rewrite Hk.
    replace (k * 16) with ((k * 8) * 2) by lia. apply Z_mod_mult.
  - (* zrh_PB1 *) clear - BIH; lia.
  - (* zrh_I *) destruct INB as [(_ & L0) | (I0' & _)]; [right; exact L0 | left; exact I0'].
  - (* zrh_band *)
    apply Forall_cons; [exact KAM|].
    apply Forall_cons; [exact SAM|]. apply Forall_cons; [exact WAM|]. apply Forall_cons; [exact PAM|].
    apply Forall_cons; [exact HAM|]. apply Forall_cons; [exact BAM|]. apply Forall_cons; [exact STA|].
    apply Forall_cons; [exact OAM'|]. apply Forall_cons; [exact IAM'|]. apply Forall_nil.
Qed.

(** *** AF6a *)
Lemma pre_af : DeflKitA6a.AF6a S p zpB X0 sp K 0 m.
Proof using CKT FL H0 HP INB ISL ISP LBK OC OLV ORW OSL OSP PSL PVB RTC SA SAP SSH ZA ZF ra.
  pose proof pre_sizes as (WS9 & HS8 & LB7).
  pose proof SA as SA0.
  destruct SA0 as (_ & PS & _ & _ & _ & _ & _ & _ & _ & _ & DZ & _ & _ & _ & _ & _ & _ & _ & _ & _ & SH).
  destruct DZ as (_ & _ & _ & _ & _ & _ & _ & _ & _ & LW & LP & LH & LB & _).
  destruct SH as (SHZ & SHS & SHW & SHP & SHH & SHB').
  rewrite LW in SHW. rewrite LP in SHP. rewrite LH in SHH. rewrite LB in SHB'. rewrite PS in SHZ.
  replace (4 * ds_lit_bufsize ds) with (ds_lit_bufsize ds * 4) in SHB' by (clear; lia).
  pose proof (regs6_facts (DSLayout.p_window p, 2 * ds_w_size ds) ltac:(in6)) as (SLW & _).
  pose proof (regs6_facts (DSLayout.p_pending_buf p, ds_lit_bufsize ds * 4) ltac:(in6)) as (SLB & _).
  cbn [fst snd] in SLW, SLB.
  unfold DeflKitA6a.AF6a, ZdDeflW4A.zp_ofB.
  cbn [ZSLayout.zp_in ZSLayout.zp_out ds_w_size ds_hash_size ds_lit_bufsize ds_strm set_strm set_gzhead cstrm_of_call
       cs_out_rev cs_avail_out cs_input zc_avail_out zc_input length Z.of_nat Z.add].
  rewrite ?arr_len_of_list, ?PS, !Z.sub_0_r.
  split; [exact RTC|]. split; [exact SHS|]. split; [exact SHW|]. split; [exact SHP|]. split; [exact SHH|].
  split; [exact SHB'|]. split; [exact SHZ|].
  split.
  { intros P' len' Q1 Q2 Q3. exact (proj1 (OSL ltac:(clear - Q1 Q2 Q3; lia) P' len' Q1 Q2 Q3)). }
  split; [exact SSH|]. split; [exact CKT|].
  split.
  { intros P' len' Q1 Q2 Q3. exact (proj1 (ISL ltac:(clear - Q1 Q2 Q3; lia) P' len' Q1 Q2 Q3)). }
  split; [exact (ZdDeflW4KitA.rwin_of_slice RNG m _ _ (2 * ds_w_size ds) SLW ltac:(clear - WS9; lia) ltac:(clear - WS9; lia))|].
  split; [exact (ZdDeflW4KitA.rwin_of_slice RNG m _ _ (ds_lit_bufsize ds * 4) SLB ltac:(clear - LB7; lia) ltac:(clear - LB7; lia))|].
  split; [exact ORW|]. intros HL.
  destruct INB as [(_ & L0) | (_ & _ & _ & _ & IRW & _)]; [exfalso; clear - HL L0; lia | exact IRW].
Qed.

(** *** DKF *)
Lemma pre_dkf : DeflKitF6a.DKF RNG K S sp p zpB X0.
Proof using FL H0 HP INB ISP LBK LOK OC OLV ORG OSP OWS PSL PVB RIMG RIMS RSTK SA SAP SPT ZA ZF ra.
  pose proof pre_sizes as (WS9 & HS8 & LB7).
  pose proof SA as SA0. destruct SA0 as (_ & PS & _).
  pose proof (regs6_facts (S, 5968) ltac:(in6)) as (SLS & _).
  pose proof (regs6_facts (DSLayout.p_window p, 2 * ds_w_size ds) ltac:(in6)) as (SLW & _).
  pose proof (regs6_facts (DSLayout.p_prev p, 2 * ds_w_size ds) ltac:(in6)) as (SLP & _).
  pose proof (regs6_facts (DSLayout.p_head p, 2 * ds_hash_size ds) ltac:(in6)) as (SLH & _).
  pose proof (regs6_facts (DSLayout.p_pending_buf p, ds_lit_bufsize ds * 4) ltac:(in6)) as (SLB & _).
  cbn [fst snd] in SLS, SLW, SLP, SLH, SLB.
  destruct (ZdLiftKit2A.slice_atA RNG m _ _ SLS ltac:(clear; lia)) as (_ & _ & RgS & WsS).
  destruct (ZdLiftKit2A.slice_atA RNG m _ _ SLW ltac:(clear - WS9; lia)) as (_ & _ & RgW & WsW).
  destruct (ZdLiftKit2A.slice_atA RNG m _ _ SLP ltac:(clear - WS9; lia)) as (_ & _ & RgP & WsP).
  destruct (ZdLiftKit2A.slice_atA RNG m _ _ SLH ltac:(clear - HS8; lia)) as (_ & _ & RgH & WsH).
  destruct (ZdLiftKit2A.slice_atA RNG m _ _ SLB ltac:(clear - LB7; lia)) as (_ & _ & RgB & WsB).
  destruct (ZdLiftKit2A.slice_atA RNG m _ _ PSL ltac:(clear; lia)) as (_ & _ & RgV & WsV).
  assert (RgK : rng RNG (sp - K) K)
    by (apply (rng_sub RNG lo (ABase.al_top L - lo)); [exact RSTK | clear - LOK; lia | clear - SPT; lia]).
  unfold DeflKitF6a.DKF, DeflBlkApi6_free.ZRF, DS6.ds6_SIZE, ZSLayout.zsl_SIZE, ZdDeflW4A.zp_ofB.
  cbn [ZSLayout.zp_in ZSLayout.zp_out ds_w_size ds_hash_size ds_lit_bufsize ds_strm set_strm set_gzhead cstrm_of_call
       cs_out_rev cs_avail_out cs_input zc_avail_out zc_input length Z.of_nat Z.add tl].
  rewrite ?arr_len_of_list, ?PS.
  split; [exact RIMG|].
  split.
  { apply Forall_cons; [exact RgK|]. apply Forall_cons; [exact RgS|]. apply Forall_cons; [exact RgW|].
    apply Forall_cons; [exact RgP|]. apply Forall_cons; [exact RgH|]. apply Forall_cons; [exact RgB|].
    apply Forall_cons; [exact RgV|]. apply Forall_cons; [exact ORG|]. apply Forall_nil. }
  split.
  { apply Forall_cons; [exact WsS|]. apply Forall_cons; [exact WsW|].
    apply Forall_cons; [exact WsP|]. apply Forall_cons; [exact WsH|]. apply Forall_cons; [exact WsB|].
    apply Forall_cons; [exact WsV|]. apply Forall_cons; [exact OWS|]. apply Forall_nil. }
  split.
  { intros HL. destruct INB as [(_ & L0) | (_ & _ & _ & _ & _ & _ & IRG)]; [exfalso; clear - HL L0; lia | exact IRG]. }
  split.
  { intros HL. destruct INB as [(_ & L0) | (_ & _ & _ & _ & _ & IWS & _)]; [exfalso; clear - HL L0; lia | exact IWS]. }
  (* r2 port: fold the image shadow range the goal shows as numerals (r2 values) back to RIMS's form *)
  let a := eval vm_compute in (shadow_of AddrAU.img_lo) in
  let b := eval vm_compute in (shadow_of AddrAU.img_hi - shadow_of AddrAU.img_lo) in
  replace a with (shadow_of AddrAU.img_lo) by (vm_compute; reflexivity);
  replace b with (shadow_of AddrAU.img_hi - shadow_of AddrAU.img_lo) by (vm_compute; reflexivity).
  exact RIMS.
Qed.

(** *** the fake region (r5 narrow form: the blocks and the buffers apart, the z_stream fake_okA) and the live blocks *)
Lemma pre_fake : DeflBlkApiF6a.lz_apart_fake L LBk S p zpB X0 /\ DeflApiF6a.fakeA S p zpB X0 sp K L LBk.
Proof using FA8 FAM FKB FKV H0 HP INB LO LOK OC OFK SA ra.
  pose proof pre_layout as (FH & FT & _ & AMIN). unfold ATOP_MIN in AMIN.
  pose proof SA as SA0. destruct SA0 as (_ & PS & _).
  pose proof (zlength_nonneg inb) as LEN0.
  pose proof (apart_fake_of L outp out_cap ltac:(clear - OC; lia) OFK) as FO.
  assert (FI : inp + zlength inb <= ABase.al_fake L \/ ABase.al_fake L + AFake_iface.FAKESZ <= inp).
  { destruct INB as [(E0 & L0) | (_ & _ & _ & IFK & _)].
    - rewrite E0, L0. left. clear - FH. unfold ABase.AIMG_HI in FH. lia.
    - exact (apart_fake_of L inp (zlength inb) LEN0 IFK). }
  pose proof (regs5_fake (S, 5968) ltac:(in5)) as FS.
  pose proof (regs5_fake (DSLayout.p_window p, 2 * ds_w_size ds) ltac:(in5)) as FW.
  pose proof (regs5_fake (DSLayout.p_prev p, 2 * ds_w_size ds) ltac:(in5)) as FP.
  pose proof (regs5_fake (DSLayout.p_head p, 2 * ds_hash_size ds) ltac:(in5)) as FHd.
  pose proof (regs5_fake (DSLayout.p_pending_buf p, ds_lit_bufsize ds * 4) ltac:(in5)) as FB.
  cbn [fst snd] in FS, FW, FP, FHd, FB.
  assert (FK0 : ABase.al_fake L + AFake_iface.FAKESZ <= sp - K)
    by (clear - FT LO LOK; unfold AFake_iface.FAKESZ, ZcDeflStmtA.DEFL_STACK_A in *; lia).
  assert (FIH : DKBase6a.IMG6A_HI <= ABase.al_fake L) by (clear - FH; unfold DKBase6a.IMG6A_HI, ABase.AIMG_HI in *; lia).
  unfold DeflBlkApiF6a.lz_apart_fake, DeflBlkApiF6a.lz_wregions_ns, DeflApiF6a.fakeA, DeflBlkApiF6a.zr_regions_ns,
    DSLayout.dsl_SIZE, DS6.ds6_SIZE, ZSLayout.zsl_SIZE, ZdDeflW4A.zp_ofB.
  cbn [ZSLayout.zp_in ZSLayout.zp_out ds_w_size ds_hash_size ds_lit_bufsize ds_strm set_strm set_gzhead cstrm_of_call
       cs_out_rev cs_avail_out cs_input zc_avail_out zc_input length Z.of_nat Z.add].
  rewrite ?arr_len_of_list, ?PS.
  split.
  { split; [| exact FKV].
    repeat apply Forall_cons; cbn [fst snd]; first [exact FS | exact FW | exact FP | exact FHd | exact FB
                                                   | exact FO | apply Forall_nil]. }
  split; [exact FAM|]. split; [exact FA8|]. split; [exact FIH|].
  split; [| exact FKV].
  apply Forall_cons; [cbn [fst snd]; right; exact FK0|].
  repeat apply Forall_cons; cbn [fst snd]; first [exact FS | exact FW | exact FP | exact FHd | exact FB
                                                 | exact FO | exact FI | apply Forall_nil].
Qed.

Lemma pre_live : DeflBlkApiF6a.lz_live LBk S p zpB X0.
Proof using FL H0 HP INB ISP LBA LBK OC OLV OSP PSL PVB SA SAP ZA ZF ra.
  pose proof SA as SA0. destruct SA0 as (_ & PS & _).
  assert (L6 : forall R, In R regs6 ->
                 exists b, In b LBk /\ ABase.ab_addr b <= fst R /\ fst R + snd R <= ABase.ab_addr b + ABase.ab_size b)
    by (intros R HR; exact (proj1 (proj2 (regs6_facts R HR)))).
  unfold DeflBlkApiF6a.lz_live, DeflBlkApiF6a.lz_wregions, DSLayout.dsl_SIZE, ZSLayout.zsl_SIZE, ZdDeflW4A.zp_ofB.
  cbn [ZSLayout.zp_in ZSLayout.zp_out ds_w_size ds_hash_size ds_lit_bufsize ds_strm set_strm set_gzhead cstrm_of_call
       cs_out_rev cs_avail_out cs_input zc_avail_out zc_input length Z.of_nat Z.add].
  rewrite ?PS.
  split; [| exact LBA].
  apply Forall_cons; [right; exact (L6 (S, 5968) ltac:(in6))|].
  apply Forall_cons; [right; exact (L6 (DSLayout.p_window p, 2 * ds_w_size ds) ltac:(in6))|].
  apply Forall_cons; [right; exact (L6 (DSLayout.p_prev p, 2 * ds_w_size ds) ltac:(in6))|].
  apply Forall_cons; [right; exact (L6 (DSLayout.p_head p, 2 * ds_hash_size ds) ltac:(in6))|].
  apply Forall_cons; [right; exact (L6 (DSLayout.p_pending_buf p, ds_lit_bufsize ds * 4) ltac:(in6))|].
  apply Forall_cons; [right; exact (L6 (pv, 112) ltac:(in6))|].
  apply Forall_cons; [exact OLV|]. apply Forall_nil.
Qed.

(** *** the rest *)
Lemma pre_dptrs : DeflApiF6a.DPTRSA S p zpB.
Proof using I0 SA ZA ZF.
  pose proof SA as SA0. destruct SA0 as (ZS & PS & S0 & _).
  destruct ZS as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & PV0 & _).
  constructor; unfold ZdDeflW4A.zp_ofB; cbn [ZSLayout.zp_in ZSLayout.zp_zalloc ZSLayout.zp_zfree]; rewrite ?PS;
    clear - S0 PV0 I0 ZA ZF; lia.
Qed.

Lemma pre_rwin : DeflKitA6a.rwin m (DSLayout.p_head p) (2 * ds_hash_size X0) /\ DeflKitA6a.rwin m S DSLayout.dsl_SIZE.
Proof using FL H0 HP INB ISP LBK OC OLV OSP PSL PVB SA SAP ZA ZF ra.
  pose proof pre_sizes as (WS9 & HS8 & LB7).
  pose proof (regs6_facts (S, 5968) ltac:(in6)) as (SLS & _).
  pose proof (regs6_facts (DSLayout.p_head p, 2 * ds_hash_size ds) ltac:(in6)) as (SLH & _).
  cbn [fst snd] in SLS, SLH. cbn [ds_hash_size set_strm set_gzhead]. unfold DSLayout.dsl_SIZE.
  split; [exact (ZdDeflW4KitA.rwin_of_slice RNG m _ _ (2 * ds_hash_size ds) SLH ltac:(clear - HS8; lia) ltac:(clear - HS8; lia))|].
  exact (ZdDeflW4KitA.rwin_of_slice RNG m _ _ 5968 SLS ltac:(clear; lia) ltac:(clear; lia)).
Qed.

Lemma pre_shrng : rng RNG (shadow_of (sp - K)) (Z.of_nat (nshz (sp - K) K)).
Proof using LOK RSSH SP16 SPT.
  apply (rng_sub RNG (shadow_of lo) (shadow_of (ABase.al_top L) - shadow_of lo)); [exact RSSH| |];
    clear - LOK SPT SP16; unfold shadow_of, nshz, ZcDeflStmtA.DEFL_STACK_A in *;
    rewrite ?Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8.
  - assert (lo / 8 <= (sp - 32768) / 8) by (apply Z.div_le_mono; lia). lia.
  - replace (sp - 32768 + 32768 - 1) with (sp - 1) by lia. rewrite Z2Nat.id.
    + Z.div_mod_to_equations. lia.
    + Z.div_mod_to_equations. lia.
Qed.

Lemma w4_pre_s : RUNPRE RNG L LBk m S p zpB X0 flush ra sp.
Proof using CKT EMA FA8 FAM FKB FKV FL H0 HP I0 I47 INB ISL ISP LBA LBK LO LOK MI O0 O47 OAP OC OFK OIMG OLV ORG ORW OSL OSP OUT OWS PSL PVB RA2 RIMG RIMS RSSH RSTK RTC SA SAP SP16 SPT SSH STK WF ZA ZF ZT.
  pose proof pre_layout as (_ & FT & T47 & AMIN). unfold ATOP_MIN in AMIN.
  pose proof (pre_rwin) as (RWH & RWS).
  pose proof (pre_fake) as (LAF & FKA).
  unfold RUNPRE.
  split.
  { constructor.
    - constructor.
      + exact pre_zrh.
      + exact (Hoare.ret_ok_even ra RA2).
      + exact pre_zr.
      + exact FL.
      + exact WF.
      + exact MI.
      + exact ZdLiftKit2A.rom_localA.
      + clear; unfold ZcDeflStmtA.DEFL_STACK_A; lia.
    - exact pre_af.
    - split; [exact SP16|]. split; reflexivity.
    - clear; unfold ZcDeflStmtA.DEFL_STACK_A; lia.
    - clear - LO LOK AMIN SPT T47; unfold HIGHMEM_LO, ZcDeflStmtA.DEFL_STACK_A in *; lia. }
  split; [exact pre_dkf|]. split; [exact pre_dptrs|]. split; [exact LAF|]. split; [exact pre_live|].
  split; [exact FKA|]. split; [exact RWH|]. split; [exact RWS|]. exact pre_shrng.
Qed.

End PreK.

Lemma w4_pre : forall za zf hdr L RNG st LBk (m : mem) (BL : N -> option ablk3) HA pv z ds S p gh
    (inb : list Z) inp outp out_cap resv ma flush (ra : word) lo sp (junk : list byte),
  ZdRepA.srep_defA_at_hz za zf hdr m BL HA pv z ds S p gh -> 0 <= hdr -> 0 < za < 2^64 -> 0 < zf < 2^64 ->
  FillWinMem.zst Segs6a.s6a_segs AddrAU.d_static_l_desc AddrAU.d_static_d_desc AddrAU.d_static_bl_desc m S p
    (ZdDeflRepA.zp_ofA inp outp resv za zf ma) (set_strm (set_gzhead ds gh) (cstrm_of_call (mkZCall inb out_cap z))) ->
  ZdRepA.zmsg_defA (zs_msg z) ma ->
  DeflSlow6_1_free.DWF (set_strm (set_gzhead ds gh) (cstrm_of_call (mkZCall inb out_cap z))) ->
  (forall b blk, In b (LibRepA.def_blksA ds) -> BL b = Some blk -> In (ArmStmtA.to_ablock blk) LBk) ->
  (exists b, In b LBk /\ ABase.ab_addr b <= pv /\ pv + 112 <= ABase.ab_addr b + ABase.ab_size b) ->
  AHEAPa L RNG st LBk m ->
  (forall b, In b LBk -> ABase.ablk (ABase.ab_addr b) (ABase.ab_addr b + ABase.ab_size b)) ->
  amem_rng (ABase.al_fake L) AFake_iface.FAKESZ -> ABase.al_fake L mod 8 = 0 ->
  Mem.mem_inv psegs m -> RtCellsA.rt_cellsA m ->
  stk psegs m lo sp -> ATOP + 4096 <= lo -> lo + K <= sp -> sp <= ABase.al_top L -> sp mod 16 = 0 ->
  stk_shz0 psegs m sp K -> bv_unsigned ra mod 2 = 0 -> Ck6aStmt.ck_tabs_shz0 m ->
  Forall (fun r => fst r + snd r <= lo \/ sp <= fst r) (ZcDeflStmtA.strm_rngsA BL pv ds) ->
  rw_cells psegs m outp [CB (Z.to_nat out_cap) junk] -> 0 <= out_cap < 2^31 -> 0 <= inp -> 0 < outp ->
  AddrAU.img_hi <= outp -> inp + zlength inb <= 2^47 -> outp + out_cap <= 2^47 ->
  (sp <= inp - 1 \/ inp + zlength inb <= lo) -> (sp <= outp - 1 \/ outp + out_cap <= lo) ->
  (forall a, outp - 1 <= a < outp + out_cap ->
     ~ MemRel.in_franges (ZcDeflStmtA.strm_rngsA BL pv ds) a /\ ~ (inp - 1 <= a < inp + zlength inb)) ->
  (forall a, outp - 1 <= a < outp + out_cap -> ~ MemRel.in_franges (FrameA.fake_out L) a) ->
  (0 < zlength inb -> ZdStmtA.slice_okA RNG m inp (zlength inb)) -> (0 < out_cap -> ZdStmtA.slice_okA RNG m outp out_cap) ->
  DeflKitA6a.rwin m outp out_cap -> CalleeF6a.win_shad_rng RNG outp out_cap -> rng RNG outp out_cap ->
  (inp = 0 /\ zlength inb = 0)
  \/ (0 < inp /\ AddrAU.img_hi <= inp - 1
      /\ (forall a, inp - 1 <= a < inp + zlength inb -> ~ MemRel.in_franges (ZcDeflStmtA.strm_rngsA BL pv ds) a)
      /\ (forall a, inp - 1 <= a < inp + zlength inb -> ~ MemRel.in_franges (FrameA.fake_out L) a)
      /\ DeflKitA6a.rwin m inp (zlength inb) /\ CalleeF6a.win_shad_rng RNG inp (zlength inb)
      /\ rng RNG inp (zlength inb)) ->
  ZdStmtA.slice_okA RNG m pv 112 ->
  (out_cap = 0 \/ exists b, In b LBk /\ ABase.ab_addr b <= outp /\ outp + out_cap <= ABase.ab_addr b + ABase.ab_size b) ->
  Forall (fun r => fst r + snd r <= ABase.al_fake L \/ ABase.al_fake L + AFake_iface.FAKESZ <= fst r)
         (ZdDeflW4A.blk_rngsA BL ds) ->
  DeflBlkApiF6a.fake_okA L LBk (pv, 112) ->
  rng RNG lo (ABase.al_top L - lo) -> rng RNG (shadow_of lo) (shadow_of (ABase.al_top L) - shadow_of lo) ->
  rng RNG AddrAU.img_lo (AddrAU.img_hi - AddrAU.img_lo) ->
  rng RNG (shadow_of AddrAU.img_lo) (shadow_of AddrAU.img_hi - shadow_of AddrAU.img_lo) ->
  0 <= flush <= 5 ->
  RUNPRE RNG L LBk m S p (ZdDeflW4A.zp_ofB inp outp resv za zf (zs_msg z) ma)
    (set_strm (set_gzhead ds gh) (cstrm_of_call (mkZCall inb out_cap z))) flush ra sp.
Proof using .
  intros. eapply w4_pre_s; eassumption.
Qed.

End Pre.
