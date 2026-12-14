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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require KReplay.
Ltac2 kr_t_ZdDeflW4PreA () := KReplay.lz_vm "##^+I47Corelib4Init9Datatypes4prod00!sF,7Numbers7BinNums1Z00C46Stdlib5Lists4List2InC>9OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees4D17b4DUAU3Tr22Zd<ZdDeflW4PreA3Pre4PreK5regs6!u125Logic2or!u'/!s@/eq00K!ueA1K!ue?2!sD=8positive!sKI1!sKG3C9!veZ2E18DSLayout8p_windowC5!wr&6ZArith6BinInt1Z3mulC:!t9Z8ZlibSpec6zmodel<DeflateState9ds_w_size!uAh6p_prev!srkhead!uny<ds_hash!uqm=p_pending_buf!u+y>ds_lit_bufsize!|S85False!|p:3and00C<!~[k7ZdStmtA9slice_okAC!}u;3fst!sC=snd!~q:x00I!t~i5AsanW5ABase6ablock00!}&<2leC!tFu7ab_addr!~I=add!tFz!{Q$!ue=t!{m_6MemRel:in_franges!y{lc;ZcDefl!z#$:strm_rngs!z$3!yF%6eq_ind!#:}~!#:}'5K!#:}:1K!#:}:1!#:}<list!#::-!sF81!uP~!uP$<!uP$_!|+$s!#?A=N00!yF\4Spec8AsanCtrl4aptr!yDkSp7LibRepA9def_blksA!#Aw;6option!#?Z=!sH'1C;!}IiZ!ti$grant_atA!s}j8Arm!#7-$to_!#50$!#82l!y>+KitA;rngs_forallK!#9X;1!tLz=!vW%sliceLB!|s:x01!zX\6Common7RunDraw:atop_rang!#>b\3Lib8RunConst4ATOP!#7&;>pow_pos_nonneg!#Fh?1!#98<pow!#<:74True!#;8=:pow!tI&!#JT'9micromega9SatDivModCZ_mod!sP&!sW'!s{;6modulo!#:qwl_fakeC45stdpp9bitvector;definitions;bv_unsigned!vo>N02I!uj5:ZM!s1';!uN%!u1$!#B;3!#7L20K!sr56VarMap1t03!sD@2!sD@1I!sD?!tF75Tauto8GFormula08!sh6=Ring!ua+7!sQ'0C!su;5eKi!#C83!u|-uni!t\?4kind01!t|F4K!t|L!su77EnvRing5PExpr!w@8!sI22!t?D3Op203K!urA1!#9IC2!utF5!wG<8B!sJ&C!zt@CZ!sT$Checker_sou!w|?bool!#T/>!sF$1!t@A=!t@0C!zl<4findK!sq@!}%0!w^E5Psatz06!sOK!#BI<3nat!sEC1!u2N!{OG6!#=Gzin_rngs_blk!{AI!#FU<2!trz:!tr'pv".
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
  ltac2:(KReplay.run1z (kr_t_ZdDeflW4PreA ()) [] "#&0cp%1p%2p%3p%4p%5p%6p'2g0000S10g000PS11Q11O2S1!s>$nS13Q12f0g001EO3g002kS14g003ES15Q!sM$3_S16Q!s`$p,1Sg004?S17g004]S18Q!s%'g005BS19!s4$!s++!s%%!sC$gS1:O1O1S1;!s,%<O1!s$44S1=f1O3Q14Q!tP$Q!tK'g006Lp,1pO1g007ZS1>Q17!t6$!s}&?g0087p,2dsO!u\$@O4S1A!su<9W!su%Q!sO%B!sO<:c!sO'>Q!t4$;o!t4+O4S1C!s`<=R!s`+g00>e!s]&!u/'!u2,D!sr'E!sr9p,2pv!s]-8!w#-!si&F!ve,S1GO4S1Hf1!xD$@JS1IO2!s$'g00@gS1Jg00ABS1Kp,3RNGp,1mg00B^S1L!tB%f2O3S1Mg00C;S1N!s;/OO4Q!sg$CXS1Pg00D2S1QQ1QQ1JQ13Q1Qf0p,3LBkO3S1R!sR%ENS!yV$EjS1Tf0O1Q!t8+3O3S1UO2Q!sG$GES1VQ1UQ!tC+3O3O2S1WQ1VQ!sb%g00GbS1Xf0!xZ%Y!uR%i201bpB0120O2!t[$4Q1S!s]$MQ1OO2p,2lo!t7$p,2spQ1MO2O2!t5$J!sP$Uf0!vA$I=S1Zf0Q1W!vR&IYg00Jgp,2BL!wU$!x;%3f!tN$[pB1000i211apB1121!t_%f0!x8'=f2!wT$LHS1\!s8%!s+$!}:+LdS1]O3i221R!u9$2S1^g00NJS1_!sl+Q1=!y70A!s73B!s73C!s73E!s7&I!y$-NdS1`!t0%O2O3!te%Q1=g00O>S1a!tK'a!tC'a!t;'a!t3'!s/%Eg00O^S1bQ12O1O3!s$'S1cO3e!s~+Q1]O3ef3f0O6!uz&3!s:$g00P>S1df4f!x1$Pg00QkS1eQ1eQ1PQ10Q10g00RIS1f!#4}%g!s-&hQ1h!z@'ef1g00SUS1i!}c'3S1j!sE$5g00U1Q1hO1S1k!x@$f1!yj$USS1lQ1hf0O2S1mO3S1n!y0'NQ!t?$!zt$gQ11f0!uN%o!{-,6O3S1p!z8&!z5%p!{+,!sD$qO2S1r!sA$o!sA$!sq+2S1s!wR$V5S1tp,3hdr!tj&!sm$qO5!ww'i233blk!y<$3O2!{W,PQ!vG,!v++!uk%!u>+!t~-7O3S1u!t~0u!t~,!sD$vO2S1wQ1sO2Q!td4uQ1v!td,!t]1!sz$!#3c,!u:&4!s>$PQ!#35+R!tL'!~s&!t^$SQ1wQ!~4'!~/6r!~#4p!~#2u!yV%!}z$w!sB%!}[&!}V/S1xf0!vPN9O3S1y!vP0y!vP,!sD$zO2S1{!vP:yQ1z!vP5S1|!tO1!{#$2Q!zz0}!s@$5Q!zp'2O1Q!za%~!tw6:O3S20O2S2!v0+VQ20!tz,!sG$2O2S23!tz$S24!t}22Q20Q22!t}3!xG4!sL%!xGE!ti';O3S25!xT&VQ25!tc,!sA$6O2S27!xl>23!xl320!xl125!xl,27!xl=28f0!w:04!w:029!w:24!w:'2:!w:6<O3S2;O2S2<!w:-;!uU,!sG$=O2S2>!w:&?!w:24Q2;Q2=!w:,!ti,5!ti1@!ti25O1Q!#4j$1O2S2AO3S2B!tU'!#4j31O3O3S2C!u3,=O3S2D!{@/2D!u0,!sD$EO2S2F!sA$C!#4j+1O3O2S2G!{U45Q2DQ2E!uB'!yN4!tI+>O3S2H!t;,!s6$I!yhN?O3S2J!yh,J!sr,!sA$KO2S2L!#3V>VQ2HQ2IO2S2M!ys4H!ys2J!ys-L!ys>Nf0!x&&7!x&1O!x&28!x&+4O2O3S2P!x#<4!x#%Q!us,@O3S2R!x#0R!uv,!sD$SO2S2T!sA$Q!x#,4!x#%U!x#48Q2RQ2S!x#0!t{,9!t{+5!t{%V!t{<5!t{%W!t{,!zU$X!t{0X!t{,!sD$YO2S2Z!sA$W!t{,5!t{%[!t{49Q2XQ2Y!t{%!yz=BO3S2\!t9,!s6$]!yzNCO3S2^!yz,^!sr,!sA$_O2S2`!yzB\Q2]O2S2a!yz4\!yz2^!yz-`!yz>b!#E8%!wc&;!wc+7!wc%c!wc<8!wc%d!uY,DO3S2e!wc0e!u\,!sD$fO2S2g!sA$d!wc,8!wc%h!wc4<Q2eQ2f!wc-!tX79!tX%i!tX,EO3S2j!tX0j!tX,!sD$kO2S2l!sA$i!tX,9!tX%m!tX4=Q2jQ2kO5!y;?FO3S2n!t7,!s6$o!y;NGO3S2p!y;,!#D+,!sA$qO2S2r!y;BnQ2oO2S2s!y;4n!y;2p!y;-r!y;>tf0!w@9;!w@%uQ2!#F40!uF'HO3S2v!u;,!s6$wO2S2x!sN$!sw4<O3O3!wU,<!wU%y!wU4@Q2vQ2w!wU+!tE1IO3S2z!tE,!s6${O2S2|!tE9=!tE1=!tE%}!tE4AQ2zQ2{O5!xr=JO3S2~!tJ,JO3S30!xrNKO3S31!xr+31!sr,!sA$2O2S33!xrB~Q30O2S34!xr4~!xr131!xr,33!xr=35!xr%33!v`9?!v`1?!v`$36!v`4D!u_,LO3S37!uT,!s6$8O5p,3LBKfEfAf=f9O4S39!#Uk$g00WLS3:fAO1!#Uu'3;g00XfQ12!#T[,!t1'0O3S3<!t1,!s6$=!#Tu43<!u[%>i241r!vq$4S3?!u%$!#T[+p,3SAPO5S3@Q1JQ3?Q1HO1Q1eQ1hQ1j!#H'22AO3S3A!sN$!#Y~%!vW62!vW12O3O4S3BO1!wK+!wQ'3!s+$!xE$C!x\0!ue'Q1HO3S3!#BU+!s7&EO2S3F!uj4D!uj%G!u7,3A!s{63BO3S3!#B=+!s7$!va6H!zL%!u'9S3I!|A=PO3S3!#BR,!s6$K!|ANQO3S3L!|A,L!sr,!sA$MO2S3N!|AA3JQ3KO2S3O!uP4J!|A2L!|A-N!|A>Pf0Q3GQ3If0fKfGfCf?O4S3Q!x$7!y7=G!y71G!y7%RO3S3S!w[-R!w[8S!tX%Tg00ZIS3U!wH:TO3S3V!vT,!s6$WO4S3X!wKLUO3S3Y!wK,Y!su,U!~l%Z!wH2S3[O2S3\!wN1VQ3WO2S3]!uC4V!uC%^!wQ-Y!wQ-Z!sE%_!wT2S3`O2S3aO2S3bg00ZdS3cp,2rcp,2AIp,1L!v1'2st!#3^$p,1m!#4d,!~\$fL!tj%p,2HPp,2H0fDf7!#4[$OBQ3UQ3\Q3ag00\IS3dQ1QQ3[Q3:fHO1Q3U!#4q$!s6&!#4l+e!vl+!sA&O1S3f!ub$!uW$]!v2$fQ1X!sF+O2S3g!ub%hf6g00\cS3i!uH$O!#T['!#fi1!s%\9!s%:!sA>!s%/F!uG%jO!#kr41S3k!s=7!s$Qg00^6S3l!uu&!vT&!s5'!u~~!u~&9Q!u<g!x<%mg00_AS3nQ1?!u0$9Q!#oL$S3oO2S3pQ1Zg00_iS3qQ1?O2S3r!ue$qQ3!|7$ZQ3qg00`GS3sQ1?!s<$S3t!#7=0S3u!s[&!si%vg00`dS3wg00a@S3x!s`%f1O3pB0000i252Ha!}i$5S3yQ3vQ3w!tF'!t'/!sF$zg00adS3{!#_>%!wG+DO1S3|O1S3}O1S3~O2S4!#?9$q!sQ$!x%&qQ3~!s1'g00bUS41!~^&~!#9X2S42Q3{g00c5S43p,1L!xa%!t5$44O2S45!s{&!sE'!t4+44!s1,1!sE+!s=$!t336Q!wY+3jO1S47O2S48Q!wD+47!wD'Q!w?%!sH%9!so3:!vZ&!w&%47!w&,!v|&4;!v|0!sh0!sF$<!tY,!vu%3}!y7$4=O1S4>O2S4?!tf->!tf3!sH$@!tf3A!tf1>!tf5B!tf1@!tf3C!wN%dPg00e:Q4=O1p,2raO2S4D!z#%4E!sd'DO2Q3v!wC-!sH%!td3F!#;Y&!s%%bg00eXS4G!~S$fDS4HQ!s3'dS4IQ11Q!s+$g00gBS4JQ11f!xr$Kf2g00g`S4LQ11O1O4f1Q!sF%3O2O4g00h>S4M!sC$g00h\S4Ng00i@S4O!s;'ikS4Pg00jJS4QQ4Qg00jjS4Rg00kJS4SQ!sQ&Q4PQ!sG$Q!sB%nS4T!tc%lYS4U!s1%m<S4V!uL$!#wj%2S4WQ!s9&9!s9+XO3g00m_S4YQ!sa$!sI':O2S4Z!s4'DO2S4[O3!u@$nFS4\O7S4]g00nfS4^Q4QO1Q4N!tp7Q!u/9Q!u&$Q4ZQ4YQ4WO4Q!sz%_Q!su&g00oHS4`!sc9_Q4]O7O8O8g00ol!sK,RO2S4ag010Nf0f2Q1`g011@S4bg011`S4cO2Q15Q!s6$2@f0f2O2Q4cO3dg012lQ11Q3qf1O3O4S4di264__ffpB2126i278__varmap!s8$7i285__wit!s5$8i294__x1!{;$9i2:4__x!#?r$:i2;4__x3!s4$;i2<4__x4!s4$<S4e!zI1SQ1Vf1f2O2S4fQ1Vf0f!#MQ%S!s=%!#<t$f2f3!#AF&f3!zJ%gQ1Vf2f!#^Y%!{W/!|Y$9!s+$:!s+$;!s+$<S4hf0!#D-+SO3S4i!#B:+_O3S4j!#Be+!s6$k!#Dv5SO3O3S4lfCfGO6i2=7__arith!v;$=i2>7__sat48!s7$>i2?!s7&9!s7$?i2@!s7%50!s7$@i2A!s7&1!s7$Ai2B!s7&2!s7$Bi2C!s7&3!s7$Ci2D!s7&4!s7$Di2E!s7&5!s7$Ei2F!s7&6!s7$Fi2G1H!s1$GQ3heO4O4Q3UQ3^Q3`Q!#A-+3mQ3pQ3uQ3yQ3zQ40Q42Q45Q46Q48Q4:Q4;Q4<Q4?Q4AQ4BQ4CQ4EQ!#3k2!s%%aQ4Gg013KS4mg0147S4n!}o$14`S4o!s1%5IS4pQ!s%'g015hS4q!#74$rO1S4!$+u$4tQ!sc$Q!s^$Q4rO2!s1'qO2S4uO3S4vO3g016GS4wO2!tN%Q4m!s_'!sh2sO2S4x!s4'pQ!tC$2S4yO3O3Q!sh%bQ4G!#|,$Q!#5}%Q!#5x,!s+'!#5e$f4!s6'JQ11f6O2f6!sB'O4O4f2Q!#67/!sb03!sx1!sh$5O2S4z!sk/!sw1O4Q!#6k%!#4D9g0173S4{!#4`U!#5|-!#C$$D!#B?$S4|Q!#6r+8Q1;O1S4}!sA%~O3S50Q4YQ4X!#5C%!t6B[!sS$|!sS&O7Q!#6f_!u+%ZQ4WO3S51Q4YQ50!tW+!t$_|!tv$Z!sr4!vzV!tf%!v?Q!tG'!#8\$O8Q4aQ4d!#7V$!#7J$!#7A$!#79$!#71$!#7%$!#6y$i2H4__x5!s4$Hi2I4__x6!s4$IS5!#TC$!s%2!#PW%f4!zF$53!#76$S!#7#%5!#C}%!#7^$5f6!#7^&6!sN%!sd$4gf5!s<'3!#7N5!#7T=!s+$H!s+$IS55f0Q4iQ4lp,2spp,2loQ4jQ4kf;fCfGO!#6X$=!#6o$!#6d$!#6Y$!#6N$!#6C$!#68$!#6,$!#5z$!#5o$!#5j%11Q3_g017WS56!#]H1fNfJf1fFfB!#6$v!#4U1xQ4v!#4/'!#4q:yQ4u!#4VZ5!s6'Kf5!#4OD!sa9z!sa23!s4/!#4EAQ!#@~:!{o@~!#Az/!sSBWg019:S57!~r'~!#4{+!#4[$O3S58!#3}h58Q!#E/+ZQ4XO3S59!#3}g!#Dg$~!sr4!#D_<!v5AQ57Q!ti+!#3SZ!#3K$S5:Q!{03J!#3#$1O2Q1Zf1Q4g!~u&Q53!#Cr$!#Cf'2!~y%JQ54Q1Zf4!#Cb$!#CV8!#3-CS5;f!$/z,aO3S5<!#CR+!s6$=!#D&+UO3S5>f<!#Cd5UO3O3S5?f;fEfIO8!#3_dO!v`%!#6y$!#=N%i2J2S!s^%J!s>$Ji2K2_H!s2$Kf1f0O2n211100001012!s/$0!#D^$Gi2L2IL!s2$Li2M1G!s]$Mi2N2L!#HU$N!si'00!si50!si$O2L!#I7$O!sREP2E!$Bl$P!sR+1!sR;Q2H!sR%Q!sRC!s+$3!sL%i2R1x!sQ112R!sQ10!sw7!sL%i2S1e!v/$Si2T3HR!#G'$Ti2U1E!sc$U!#e;$!$BN+f2!$BM0!s62C!s62E!s62H!s6%!$H^,!t'03!t'2!s61C!s62E!s62H!s6%!t'+!#la<4O3S5@!{`,!s6$A!#laM5O3S5B!#Mt&Q5B!sr,!$'q$5C!#l^@5@Q5A!#jP45@O!#l[/5B!#h0+5CO!#l[:!$H6+Af4O3Q!$H1%AQ1^g019aS5D!sG'=Q1AO!$Gi1AO3S5E!w@/!sK3C!s73E!s7&!w3&S5FO2Q1_Q5EQ5FQ!$Gs%AO!#se%3!t8'!$G+-A!$G+%5!$G+,5!s:$Q1df6!uo%!$CYQ8O3S5GO!#}+,5G!wa,!sD$HO2S5I!$@/85GQ5H!$CY:!t]0|!s:%!yy4!sh%!y_Ey!yR&{!y=>5I!y54G!y511y!y5,1{!y5<S5J!$CmF2!$$]+27!v?925Q26!$CH55K!t&1!$C4$~Q1JQ!$>L$!$>%32!$>%2!sr%!vo4!sL%!voD!$=R$SQ2F!$Ap>>!$#v3;!vo12D!$,j,F!vo>L!$Ap'!$A\$!$AH-2!yy$M!sy'M!$@{$5N!$@{4HQ2I!$@{0!$@g$!$@I'2CQ!$=p$!s4%LQ!$?O8JQ2K!$?O;!$:l$!v`EX!v`&Z!v`?T!v`4R!v`2X!v`-Z!v`>Of0Q!$>I$!$>-'2QQ2\!ud,aQ!$=48\Q2]!ud/!$<q'2WQ!$:B$!s4%`Q!$;w8^Q2_!$;w9!$7V$!vJEj!vJ&l!vJ?g!vJ4e!vJ2j!vJ-l!vJ>Pf0Q!$:j'2dQ2n!u\,sQ!$9p8nQ2o!$9p/2i!$5>-2rQ!$8v8pQ2q!$8v7!$4a$!v:Ez!v:&|!v:?x!v:4v!v:2z!v:-|!v:>Q!$28$2u!tH&!sd$34Q!$6u8~Q30!$6u,33Q!$5~731Q32!$5~537Q38!#>fMMO3S5RO!#>f'!$Eq,!sA$SO2S5T!$+IA!tB$2S5U!$#y37!vR15R!#>l,T!vR>V!vR%5TQ!$5:@NO3S5W!u&,!s6$XO5Q39Q3;Q3@Q!$2&$3GQ!$00>RO3S5!$&o,!s6$Z!veNSO3S5[!ve,[!sr,S!#BM$\!#BMAYQ5Z!#BM5Y!v_2[!v_-\!v_>]!$0&&Q3QQ3TQ!$-Y;VO3S5!$GS,!s6$_O4S5`!utLWO3S5a!ut,a!su,W!ut%b!$-Y25cO2S5d!uz1^Q5_O2S5e!u}4^!uL%f!v$-a!v$-b!sE%g!$-Y25hO2S5iO2S5jQ!$-TZ!te$!$-T<5dQ5iQ!$-O$5c!$-O,!$-:'3f!u7$!u+$eQ!$,r%5kf6!#\cf4eQ4h!#_,$5<Q5=Q!#o$&!#R@dQ5k!#me'5fQ5h!t~g52Q!#a,7!u3$!#a,p5gQ!#a$~4FQ5:Q!#WH0cO3S5l!|$,!s6$mQ5>f<Q!#V{~O4O!#s7$!#Vu%!s+$!#VoC!s+$L!sR$M!s+$!#V^C!s+$O!sLHP!#U~G!#VLO!#VG\!u`$S!s+$T!sR$!#V62B!#QM$!#Ty,!s61E!s62H!s6%!#Ty,!sq-5!sq2!s61E!s62H!s6%!sq&Q!$ih$!sq'6!#S3+BQ1^Q!#S-/B!#S-2BO3S5n!tZ/!s:&o!t^/!s_3E!s7&!tP$S5pO2S5qO2Q5DQ5nQ5qQ1_Q5oQ5p!#S=&B!#S=$!#S?+B!#S?0B!#S?%7!#S?,7!#S?'8!#S?H!$j7$!$il31!$il8!#Rb65K!s:%Q!$gm$!#PlC!$e4+2F!#Pl9!$d_-!#Pl-r!#Pl;!#M}$!#Mr32!#Mr2!sr%Q!$bs$!#Nv:RO2S5s!ts'T!#Nv%t!#Nv4!$aV-!uL%!#Nv5!$`v+2Z!#Nv9!$`I+O2Q2b!#M$8!$]%+2g!#M$9!$\T+!t\&!#M$-!$\7+2l!#M$9!$[b&O2Q2t!#K22v!sf,x!#K29!$Ws&O!#K2-!#H\+2|!#K29!$W4$O2Q!$TN&2uQ!$V;$!#?k$U!#I<8!#G8$!#I<+5T!#I<85RQ5S!#I<55WQ5X!#EUMOO3S5!$w?&VQ5!$xt,!sA$vO2S5w!#EXA!tB$2S5!#Lh35WO!#E[0!$wb,5!$wb=5y!#I<%w!#I<8!$Oy$!#Hz<3XQ3bO2!#FHJXO3S5!$]+,!s6${O4S5|!vgLYO3S5}!vg,}!su,Y!#FH$~!#FH260O2S61!vj1zQ5{O2S6!#IG4z!v9$63!vm-}!vm-~!sE%4!#FH265O2S66O2S67!#FH\zQ5{!#FH<61Q66!#FH%60!#FH:!#SD%62!#FH&68!#FHtlQ5m!#FHn68!#FH'63Q65!#FH~!u3$!#FHp64!#FH~!#FH7eO3S69!|$,!s6$:!#FH~!#FH~!#FH~!#FH~!#FHUC!#Db$!#EE,!s61H!s6%!#EE'!s_-7!s_2!s61H!s6%!s_$Q!#kw$!s_'8!#E|+C!#E|3C!#E|2CO3S6;!#E|0!s:$<!#E|0!s:$=!#F#0C!tQ&S6>O2S6?O2S6@!#F&$6;Q6@!s/$<Q6?Q1_Q6=Q6>!#F3&C!#F3&!#F5+C!#F50C!#F5%9!#F5,9!#F5':!#F5I!#md81!#md8!#F57!$j?$0Q!#l2$!#F5C!#kE/!#F58!#kE-!#F5,6A!#F5<s!s+$t!#F54!#E10!sr%Q5O!#F5>\O2S6!#EP'a!#F5$6C!#F54!#jW-O!#F5:!#j_0!#F57!#j_+O2Q!#hk$!#F54!#hq0!#F57!#hq+O!#F54!#hy0!#F57!#hy&O2Q5Q!#F52~!sf+34!#F59!#g3&!t8,i!#EU-33!#F58!#gC%O2Q!#dw&2uQ5!%,Z+5x!#F58!#D1$!#F5,w!#F59uQ5vO5Q3P!t+%3N!#Cg8!#c[$!#Cg<5`Q5j!#CgLZO3S6!%4c,!s6$E!#GMM[O3S6FO!#Cd&6F!sr,[O!{w$G!#Cd3HO2S6!#ga$!#Cd&6DQ6EO2S6J!#Cd26!$rR$6K!#Cd+6F!#Cd+6G!sE%L!#Cd3MO2S6NO2!#Ca[!tb$!#Ca=IQ6N!#Ca&H!#Ca96!#zA%6J!#Ca'O!#Cas69Q6:!#CaoO!#Ca+KQ6M!#Ca~!u3$!#CaqL!#Ca~!#Ca7gO3S6P!{},!s6$Q!#Ca~!#Ca~!#Ca~!#Ca~!#CaUE!#BG$!#Bp,8!#Bp+!sM/9!sM29!sM&!#^H%!sM':!#C=+E!#C=3E!#C=2EO3S6R!#C=0!s:$S!#C=0!s:$T!#C=0!s:$U!#C@%VO2S6WO2S6X!#C@%RQ6X!s/$SQ6W!s/$TQ6VQ1_Q!s[$!#CI&E!#CI+!#CK+E!#CK0E!#CK%;!#CK,;!#CK'<!#CKH!#`C91!#`C8!#CK66A!s:%!#`_%!#CKC!#_r/!#CK8!#_r-!tI,!#CH;!#BO$!#BD32!#BD2!so%!#`k$!#CH;!#`q/!tm64!#`q0O!#CB:!#`y0!#CB7!#`y+!#`{'!#CB4!#a%0!#CB7!#a%+O!#CB4!#a10!#CB7!#a1&!#a3&!#CB-37!sf+5U!#CB8!#a9'!t8,i!#Bb/T!#CB8!#aI%O2Q!#^}&2uQ5!%Zc+3O!#bQ9!#_3$!sN,N!$+g9LQ3MO5Q5]!#`'%\!#`'9VQ3W!#CB>|Q67!#CBL\O3S6!$&@,!s6$!$&@N]O3S6!$&@+6!$&@,]!#CB$!$&@2S6]O2S6^!sw$!#CB'YQ6ZO2S6_!#CB3!sc$S6`!#CB,!$&L,6\!sE%a!#CB3bO2S6c!#CB^YQ6Z!#CB=^Q6c!#CB&]!#CB:!%28%6_!#CB'd!#CBtPQ6Q!#CBod!#CB+`Q6b!#CB~!u3$!#CBqa!#CB~!#CB7iO3!{z,iO3!#C<~!#C<~!#C<~!#C<~!#C<UH!#BF$IO!#C&-Hf;!s;$!#['%!s;'<!#Bp+H!s+$!$=52<Q3=!#64M1O3S6e!#64+!%UF,!%`f$6f!#rt73>!#5\,e!#5\,fO!#rM:!se$2!$;yB3DQ3!#TaE3!#QA%3!$L\83G!tm,3!$L@,3!$L@=6g!#:J+!#:D0!%|l%G!teD!sO$!vk'!s\+2S6h!tt4S6iQ!#9n'6h!#9c1!so&O2S6j!u@+!s;$!w1-h!sG%k!#9g3lO2S6mO2p,3PSLQ3UQ6iQ6mp,3PV!#9$$jQ6lf1Q11Q6kg01:;!#4S21f0O!~@%!~F0Q6ge!s6$Ki2V3SP!{i%V!~KCf=f0O6!{c/IQ1IQ2Nf0n!}~'!|\&f0O1!~<-2!sx$!s'$!sFp1!sFui2W2H!%}P$W!{R%o").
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
