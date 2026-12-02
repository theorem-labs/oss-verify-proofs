(* AU port of the 11-15 text D17b/Both/D6A/CompressBlk6a_6.v (md5         ): module paths and names by the port rules;
   image literals by AddrAU name. Proof using pins: 4. *)
(*            (shared C5               , rules                ):                                    ,                 11-15 text                                 (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*                             (      ): over                                                                   1 border Require(s) re-pointed at the twin's D17b/ texts, 1 line(s) changed; nothing else differs *)
(* b4 (seat of             ): compress_block on the both image, one symbol, the loop, the whole walk and the contract, made by                           from the ASan text. What the both code changes: the loop's head f + 0xcc and END_BLOCK f + 0xeb4; the sites' registers as parts 2 - 5 state them; SPLA m0 (the frame's three spills behind the prologue) carried to the three sites that read one; FRMA_end for END_BLOCK. The other comments are the ASan text's. *)
(* unit-d            (ASan trees.c): compress_block on the dsl ASan image, part 6: one symbol, the loop, the whole
   walk, and TreesApiF6a.compress_block_run6aF. U's D6U/CompressBlk6u_4 composition over the ASan sites. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import
  SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux DSLayout FillWinMem TreeMem BitsModel BitsModel2 RomRead TreesRod BitsLib
  TrSmallModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import
  ZIface DeflateState Trees LmatchModel FillWinModel TreeModel SendModel TreesTab CompressModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require Import CompressBlk6u_1.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DS6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TreesApi6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TrApi6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TreesRodA6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TreesApiF6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require CompressBlk6a_1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require CompressBlk6a_2. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require CompressBlk6a_3. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require CompressBlk6a_4. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require CompressBlk6a_5.
Import ListNotations.
Local Open Scope Z_scope.
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
Local Opaque length_code_a dist_code_a extra_lbits_a base_length_a extra_dbits_a base_dist_a
             static_ltree_fc static_ltree_dl static_dtree_fc static_dtree_dl bl_order_a extra_blbits_a.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

Section Walk.
Variables (F : franges) (mem0 mem : word -> option byte).
Variables (S : Z) (p : ds_ptrs) (PBL : Z) (ds : deflate_state) (ra : word) (sp : Z).
Variables (LT DT : Z) (lfc ldl dfc ddl : arr) (RNG : footprint).
Local Abbreviation PB := (p_pending_buf p).
Local Abbreviation LB := (ds_lit_bufsize ds).
Local Abbreviation sn := (ds_sym_next ds).
Local Abbreviation BRm := (BR6a F mem0 S p PBL).

Hypothesis HH : CompressBlk6a_1.CBHa F mem0 mem S p PBL ds ra sp LT DT lfc ldl dfc ddl RNG.

Let Hok : compress_block_ok PBL ds lfc ldl dfc ddl := CompressBlk6a_1.cba_ok _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let Hsn : 0 <= sn /\ sn + 3 < 2 ^ 31 := CompressBlk6a_1.cba_sn _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let HLBr : 0 <= LB < 2 ^ 32 := CompressBlk6a_1.cba_LB _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HH.

Local Abbreviation PURE := (CompressBlk6a_1.PURE PBL ds).
Local Abbreviation GIF := (CompressBlk6a_1.GIF S p PBL sp).
Local Abbreviation CI := (CompressBlk6a_1.CI F mem0 S p PBL ds).
Local Abbreviation KREGSA := (CompressBlk6a_1.KREGSA S sp LT DT).
Local Abbreviation CLOBI := CompressBlk6a_1.CLOBI.
Local Abbreviation FRMA_keep := (CompressBlk6a_1.FRMA_keep F mem0 mem S p PBL ds ra sp LT DT lfc ldl dfc ddl RNG HH).
Local Abbreviation SPLA := (CompressBlk6a_1.SPLA S sp).
Local Abbreviation SPLA_keep := (CompressBlk6a_1.SPLA_keep F mem0 mem S p PBL ds ra sp LT DT lfc ldl dfc ddl RNG HH).
Local Abbreviation FRMA_end := (CompressBlk6a_5.FRMA_end S sp).
Local Abbreviation lit_siteA := (CompressBlk6a_2.lit_siteA F mem0 mem S p PBL ds ra sp LT DT lfc ldl dfc ddl RNG HH).
Local Abbreviation lt_blkA := (CompressBlk6a_2.lt_blkA F mem0 mem S p PBL ds ra sp LT DT lfc ldl dfc ddl RNG HH).
Local Abbreviation head_blkA := (CompressBlk6a_2.head_blkA F mem0 mem S p PBL ds ra sp LT DT lfc ldl dfc ddl RNG HH).
Local Abbreviation lcode_siteA := (CompressBlk6a_3.lcode_siteA F mem0 mem S p PBL ds ra sp LT DT lfc ldl dfc ddl RNG HH).
Local Abbreviation lx_siteA := (CompressBlk6a_3.lx_siteA F mem0 mem S p PBL ds ra sp LT DT lfc ldl dfc ddl RNG HH).
Local Abbreviation dd_blkA := (CompressBlk6a_4.dd_blkA F mem0 mem S p PBL ds ra sp LT DT lfc ldl dfc ddl RNG HH).
Local Abbreviation dcode_siteA := (CompressBlk6a_4.dcode_siteA F mem0 mem S p PBL ds ra sp LT DT lfc ldl dfc ddl RNG HH).
Local Abbreviation dextra_siteA := (CompressBlk6a_4.dextra_siteA F mem0 mem S p PBL ds ra sp LT DT lfc ldl dfc ddl RNG HH).
Local Abbreviation d_code_idx := CompressBlk6a_4.d_code_idx.
Local Abbreviation dc_idx_range := CompressBlk6a_4.dc_idx_range.
Local Abbreviation pro_blkA := (CompressBlk6a_5.pro_blkA F mem0 mem S p PBL ds ra sp LT DT lfc ldl dfc ddl RNG HH).
Local Abbreviation end_blkA := (CompressBlk6a_5.end_blkA F mem0 mem S p PBL ds ra sp LT DT lfc ldl dfc ddl RNG HH).

Local Ltac frw H1 H2 := let r := fresh "r" in let Hr := fresh "Hr" in intros r Hr; rewrite (H2 r Hr); exact (H1 r Hr).

Lemma sbs_if1 : forall s (c : bool) v l,
  sbs_run s (if negb c then [(v, l)] else []) = (if c then s else send_bits s v l).
Proof using . intros s [|] v l; reflexivity. Qed.

Lemma room_if1 : forall s (c : bool) v l,
  sbs_ok PBL s (if negb c then [(v, l)] else []) -> c = false -> sb_room PBL s l.
Proof using HLBr Hsn. intros s [|] v l H E; [discriminate|]. cbn in H. tauto. Qed.

(* ---- one symbol, from the loop head to the loop head or END_BLOCK (U's sym_step) ---- *)
Lemma sym_stepA : forall regs m0 m s sx,
  CI m0 m s -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.agree_out GIF mem m0 -> SPLA m0 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.CompressModel.sym_ok PBL s lfc ldl dfc ddl sx -> sx + 3 < 2 ^ 31 ->
  KREGSA regs sx ->
  let s' := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.SendModel.sbs_run s (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.CompressModel.sym_calls s lfc ldl dfc ddl sx) in
  exists R m',
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_compress_block + 0xcc)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
           (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (if sx + 1 + 1 + 1 <? sn then ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_compress_block + 0xcc)) : word)
                    else ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_compress_block + 0xeb4)) : word)) m' OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ CI m0 m' s' /\ KREGSA R (sx + 1 + 1 + 1)
    /\ (forall r : reg, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r CLOBI = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs r).
Proof using HLBr Hsn.
  intros regs m0 m s sx HCI HAG0 HSPL0 Hsok Hsx3 HK. cbv zeta.
  destruct Hsok as (Hsx0 & Hroom & Hdist & Hlenl & Hlend & Hsbs).
  pose proof HCI as (HB & HRC & HP & HAG). pose proof HP as (Ppb & Pbinv & Pfc & Pdl & PLB & Psn & Plen).
  rewrite PLB in Hroom.
  destruct (head_blkA regs m0 m s sx HCI HAG0 Hsx0 Hroom Hsx3 HK) as (R1 & Hms1 & K1 & Q27 & Q26 & Hfr1).
  (* b4, the both image: the frame's spills in each memory a site that reads one starts from *)
  pose proof (SPLA_keep m0 m HAG HSPL0) as HSPLm.
  pose proof (sym_dist_range s sx) as Hdr.
  assert (Hlc : 0 <= sym_lc s sx < 256).
  { rewrite sym_lc_eq; [apply wb_range | exact Ppb | rewrite Plen, PLB; lia]. }
  replace (sx + 1 + 1 + 1) with (sx + 3) by lia.
  unfold sym_calls in *. cbv zeta in Hsbs. cbv zeta. revert Hsbs.
  destruct (Z.eqb_spec (sym_dist s sx) 0) as [CD|CD]; intros Hsbs.
  - (* a literal *)
    cbn [sbs_run] in *. destruct Hsbs as (Hl & Hr & _). specialize (Hlenl CD).
    destruct (lit_siteA R1 m0 m s sx (sym_lc s sx) HCI HAG0 Hlc (conj Hsx0 Hsx3) Hr Hlenl K1 Q27 HSPLm)
      as (R2 & m2 & Hms2 & HCI2 & K2 & Hfr2).
    destruct (lt_blkA R2 m0 m2 _ sx HCI2 HAG0 (conj Hsx0 Hsx3) K2) as (R3 & Hms3 & K3 & Hfr3).
    exists R3, m2. split.
    { eapply mstepsF_trans; [exact Hms1|]. eapply mstepsF_trans; [exact Hms2 | exact Hms3]. }
    split; [exact HCI2|]. split; [exact K3|].
    intros r Hr'. rewrite (Hfr3 r Hr'), (Hfr2 r Hr'). exact (Hfr1 r Hr').
  - (* a match *)
    unfold LITERALS in *.
    replace (arr_get length_code_a (sym_lc s sx) + 256 + 1) with (arr_get length_code_a (sym_lc s sx) + 257) in * by lia.
    rewrite !sbs_run_app. cbn [sbs_run]. rewrite !sbs_if1.
    pose proof (length_code_bound (sym_lc s sx)) as Hcode.
    assert (Hd1 : 0 <= sym_dist s sx - 1 < 32768) by (specialize (Hdist CD); lia).
    replace (sym_dist s sx) with (sym_dist s sx - 1 + 1) in Q26 by lia.
    specialize (Hlend CD). destruct Hlend as [HLENl HLENd].
    apply sbs_ok_app in Hsbs as (Hs1 & Hsbs). cbn [sbs_run sbs_ok] in Hs1. destruct Hs1 as (Hl1 & Hr1 & _).
    apply sbs_ok_app in Hsbs as (Hs2 & Hsbs).
    apply sbs_ok_app in Hsbs as (Hs3 & Hs4).
    rewrite ?sbs_run_app in Hs3. rewrite ?sbs_run_app in Hs4. cbn [sbs_run] in Hs2, Hs3, Hs4.
    rewrite ?sbs_if1 in Hs3. rewrite ?sbs_if1 in Hs4.
    cbn [sbs_ok] in Hs3. destruct Hs3 as (Hl3 & Hr3 & _).
    (* the length code, then its extra bits *)
    destruct (lcode_siteA R1 m0 m s sx (sym_lc s sx) (sym_dist s sx - 1) HCI HAG0 Hlc (conj Hsx0 Hsx3) Hd1 Hr1 HLENl
                K1 Q27 Q26)
      as (R2 & m2 & Hms2 & HCI2 & K2 & T27 & T26 & T24 & T1 & T25 & T6 & T10 & Hfr2).
    assert (HSPL2 : SPLA m2) by (destruct HCI2 as (_ & _ & _ & HAG2); exact (SPLA_keep m0 m2 HAG2 HSPL0)).
    destruct (lx_siteA R2 m0 m2 _ sx (sym_lc s sx) (sym_dist s sx - 1) (arr_get length_code_a (sym_lc s sx))
                HCI2 HAG0 Hlc (conj Hsx0 Hsx3) Hd1 eq_refl
                ltac:(intros CZ; eapply room_if1; [exact Hs2 | apply Z.eqb_neq; exact CZ])
                K2 T27 T26 T24 T1 T25 T6 T10 HSPL2)
      as (R3 & m3 & Hms3 & HCI3 & K3 & U26 & Hfr3).
    (* the distance's table index *)
    destruct (dd_blkA R3 m3 sx (sym_dist s sx - 1) (conj Hsx0 Hsx3) Hd1 K3 U26)
      as (R4 & Hms4 & K4 & V27 & V10 & V6 & Hfr4).
    (* the distance code, then its extra bits *)
    pose proof (base_dist_le (sym_dist s sx - 1) Hd1) as Hbdle.
    pose proof (dc_idx_range (sym_dist s sx - 1) Hd1) as Hidx.
    rewrite (d_code_idx (sym_dist s sx - 1)) in Hbdle, HLENd, Hr3, Hs4 |- * by lia.
    pose proof (dist_code_bound (CompressBlk6a_4.dc_idx (sym_dist s sx - 1))) as Hdc.
    destruct (dcode_siteA R4 m0 m3 _ sx (CompressBlk6a_4.dc_idx (sym_dist s sx - 1)) (sym_dist s sx - 1)
                HCI3 HAG0 Hidx (conj Hsx0 Hsx3) Hd1 Hr3 HLENd K4 V27 V10 V6)
      as (R5 & m5 & Hms5 & HCI5 & K5 & W27 & W24 & W26 & W25 & W6 & W10 & Hfr5).
    assert (HSPL5 : SPLA m5) by (destruct HCI5 as (_ & _ & _ & HAG5); exact (SPLA_keep m0 m5 HAG5 HSPL0)).
    destruct (dextra_siteA R5 m0 m5 _ sx (arr_get dist_code_a (CompressBlk6a_4.dc_idx (sym_dist s sx - 1)))
                (sym_dist s sx - 1) HCI5 HAG0 Hdc (conj Hsx0 Hsx3) Hd1
                ltac:(intros CZ; eapply room_if1; [exact Hs4 | apply Z.eqb_neq; exact CZ])
                Hbdle K5 W27 W24 W26 W25 W6 W10 HSPL5)
      as (R6 & m6 & Hms6 & HCI6 & K6 & Hfr6).
    destruct (lt_blkA R6 m0 m6 _ sx HCI6 HAG0 (conj Hsx0 Hsx3) K6) as (R7 & Hms7 & K7 & Hfr7).
    exists R7, m6. split.
    { eapply mstepsF_trans; [exact Hms1|]. eapply mstepsF_trans; [exact Hms2|]. eapply mstepsF_trans; [exact Hms3|].
      eapply mstepsF_trans; [exact Hms4|]. eapply mstepsF_trans; [exact Hms5|]. eapply mstepsF_trans; [exact Hms6 | exact Hms7]. }
    split; [exact HCI6|]. split; [exact K7|].
    intros r Hr'. rewrite (Hfr7 r Hr'), (Hfr6 r Hr'), (Hfr5 r Hr'), (Hfr4 r Hr'), (Hfr3 r Hr'), (Hfr2 r Hr').
    exact (Hfr1 r Hr').
Qed.

(* ---- the loop (U's loop_run) ---- *)
Lemma loop_runA : forall fuel regs m0 m s sx,
  CI m0 m s -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.agree_out GIF mem m0 -> SPLA m0 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.CompressModel.cb_ok PBL fuel s lfc ldl dfc ddl sx -> 0 <= sx < sn ->
  sn - sx <= 3 * Z.of_nat fuel -> KREGSA regs sx ->
  let s' := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Trees.compress_block_loop fuel s lfc ldl dfc ddl sx in
  exists R m',
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_compress_block + 0xcc)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
           (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_compress_block + 0xeb4)) : word) m' OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ CI m0 m' s' /\ (exists sx', KREGSA R sx')
    /\ (forall r : reg, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r CLOBI = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs r).
Proof using HLBr Hsn.
  induction fuel as [|f IH]; intros regs m0 m s sx HCI HAG0 HSPL0 Hcok Hsx Hf HK; [lia|].
  cbv zeta. rewrite cb_loop_S. cbv zeta.
  cbn [cb_ok] in Hcok. destruct Hcok as (Hsym & Hrest).
  pose proof Hsn as Hsn'.
  destruct (sym_stepA regs m0 m s sx HCI HAG0 HSPL0 Hsym ltac:(lia) HK) as (R1 & m1 & Hms1 & HCI1 & K1 & Hfr1).
  assert (Esn : ds_sym_next (sbs_run s (sym_calls s lfc ldl dfc ddl sx)) = sn).
  { destruct HCI1 as (_ & _ & HP1 & _). destruct HP1 as (_ & _ & _ & _ & _ & Psn1 & _). exact Psn1. }
  rewrite Esn in Hrest |- *.
  destruct (Z.ltb_spec (sx + 1 + 1 + 1) sn) as [CL|CL].
  - destruct (IH R1 m0 m1 _ (sx + 1 + 1 + 1) HCI1 HAG0 HSPL0 Hrest ltac:(lia) ltac:(lia) K1)
      as (R2 & m2 & Hms2 & HCI2 & K2 & Hfr2).
    exists R2, m2. split; [eapply mstepsF_trans; [exact Hms1 | exact Hms2]|].
    split; [exact HCI2|]. split; [exact K2|]. frw Hfr1 Hfr2.
  - exists R1, m1. split; [exact Hms1|]. split; [exact HCI1|]. split; [exists (sx + 1 + 1 + 1); exact K1|]. exact Hfr1.
Qed.

(* ---- the walk: prologue, the loop when sym_next <> 0, END_BLOCK, epilogue ---- *)
Theorem compress_block_runA : forall regs,
  getr regs 10 = zw S -> getr regs 11 = zw LT -> getr regs 12 = zw DT -> getr regs 2 = zw sp -> getr regs 1 = ra ->
  exists R m',
    mstepsF s6a_segs RNG (mkst regs ((waddr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_compress_block) : word) mem s6a_rom) (mkst R ra m' s6a_rom)
    /\ BRm m' (compress_block ds lfc ldl dfc ddl)
    /\ trees_rod_clearA m'
    /\ getr R 2 = getr regs 2
    /\ (forall r : reg, reg_in r CB_CLOB6a = false -> getr R r = getr regs r).
Proof.
  intros regs P10 P11 P12 P2 P1.
  destruct Hok as (HBI & HPB & Hcb & Hendl & Hend).
  destruct (pro_blkA regs P10 P11 P12 P2) as (R1 & m1 & Hms1 & HCI1 & HAG1 & HFE1 & HF1 & HKl & HE1 & Hfr1).
  unfold compress_block. unfold END_BLOCK in *.
  destruct (Z.eqb_spec sn 0) as [CZ|CZ].
  - (* sym_next = 0: straight to END_BLOCK *)
    cbn [negb] in Hend |- *. cbn [sbs_ok] in Hend. destruct Hend as (_ & Hroom0 & _).
    destruct (end_blkA R1 m1 m1 ds regs HCI1 HAG1 HFE1 P1 Hroom0 Hendl HE1)
      as (R2 & m2 & Hms2 & HB2 & HRC2 & E1 & E8 & E9 & E18 & E19 & E20 & E21 & E22 & E23 & E24 & E25 & E26 & E27
          & E2 & Hfr2).
    exists R2, m2. split; [eapply mstepsF_trans; [exact Hms1 | exact Hms2]|].
    split; [unfold send_code; exact HB2|]. split; [exact HRC2|].
    split; [rewrite E2, P2; reflexivity|].
    apply (frame_fix R2 regs 2%bv); [rewrite E2, P2; reflexivity|].
    apply (frame_fix R2 regs 1%bv); [rewrite E1, P1; reflexivity|].
    apply (frame_fix R2 regs 8%bv); [exact E8|]. apply (frame_fix R2 regs 9%bv); [exact E9|].
    apply (frame_fix R2 regs 18%bv); [exact E18|]. apply (frame_fix R2 regs 19%bv); [exact E19|].
    apply (frame_fix R2 regs 20%bv); [exact E20|]. apply (frame_fix R2 regs 21%bv); [exact E21|].
    apply (frame_fix R2 regs 22%bv); [exact E22|]. apply (frame_fix R2 regs 23%bv); [exact E23|].
    apply (frame_fix R2 regs 24%bv); [exact E24|]. apply (frame_fix R2 regs 25%bv); [exact E25|].
    apply (frame_fix R2 regs 26%bv); [exact E26|]. apply (frame_fix R2 regs 27%bv); [exact E27|].
    intros r Hr. rewrite (Hfr2 r) by (eapply reg_in_sub; [|exact Hr]; reflexivity).
    apply Hfr1. eapply reg_in_sub; [|exact Hr]; reflexivity.
  - (* the loop, then END_BLOCK *)
    pose proof (HKl CZ) as K1. specialize (Hcb CZ). specialize (HF1 CZ).
    assert (HSPL1 : SPLA m1) by (eapply CompressBlk6a_1.FRMA_SPLA; exact HF1).
    replace (negb false) with true by reflexivity. cbn [negb] in Hend.
    pose proof Hsn as Hsn'.
    destruct (loop_runA (Z.to_nat sn) R1 m1 m1 ds 0 HCI1 HAG1 HSPL1 Hcb ltac:(lia) ltac:(lia) K1)
      as (R2 & m2 & Hms2 & HCI2 & (sx' & K2) & Hfr2).
    set (sL := compress_block_loop (Z.to_nat sn) ds lfc ldl dfc ddl 0) in *.
    pose proof HCI2 as (_ & _ & _ & HAG2).
    pose proof (FRMA_keep m1 m2 regs HAG2 HF1) as HF2.
    assert (HFE2 : FRMA_end m2 regs) by (eapply CompressBlk6a_5.FRMA_end_of; exact HF2).
    destruct K2 as (HE2 & _).
    cbn [sbs_ok] in Hend. destruct Hend as (_ & Hroom0 & _).
    destruct (end_blkA R2 m1 m2 sL regs HCI2 HAG1 HFE2 P1 Hroom0 Hendl HE2)
      as (R4 & m4 & Hms4 & HB4 & HRC4 & E1 & E8 & E9 & E18 & E19 & E20 & E21 & E22 & E23 & E24 & E25 & E26 & E27
          & E2 & Hfr4).
    exists R4, m4. split.
    { eapply mstepsF_trans; [exact Hms1|]. eapply mstepsF_trans; [exact Hms2 | exact Hms4]. }
    split; [unfold send_code; exact HB4|]. split; [exact HRC4|].
    split; [rewrite E2, P2; reflexivity|].
    apply (frame_fix R4 regs 2%bv); [rewrite E2, P2; reflexivity|].
    apply (frame_fix R4 regs 1%bv); [rewrite E1, P1; reflexivity|].
    apply (frame_fix R4 regs 8%bv); [exact E8|]. apply (frame_fix R4 regs 9%bv); [exact E9|].
    apply (frame_fix R4 regs 18%bv); [exact E18|]. apply (frame_fix R4 regs 19%bv); [exact E19|].
    apply (frame_fix R4 regs 20%bv); [exact E20|]. apply (frame_fix R4 regs 21%bv); [exact E21|].
    apply (frame_fix R4 regs 22%bv); [exact E22|]. apply (frame_fix R4 regs 23%bv); [exact E23|].
    apply (frame_fix R4 regs 24%bv); [exact E24|]. apply (frame_fix R4 regs 25%bv); [exact E25|].
    apply (frame_fix R4 regs 26%bv); [exact E26|]. apply (frame_fix R4 regs 27%bv); [exact E27|].
    intros r Hr. rewrite (Hfr4 r) by (eapply reg_in_sub; [|exact Hr]; reflexivity).
    rewrite (Hfr2 r) by (eapply reg_in_sub; [|exact Hr]; reflexivity).
    apply Hfr1. eapply reg_in_sub; [|exact Hr]; reflexivity.
Qed.

End Walk.

Theorem compress_block_run6aF_ok : TreesApiF6a.compress_block_run6aF.
Proof.
  unfold TreesApiF6a.compress_block_run6aF.
  intros RNG F mem0 mem S p PBL ds ra sp LT DT lfc ldl dfc ddl regs Hret HLb HCF HB HRC Hok HT HLT HDT Hsn HLBr HPBL
    HS8 HPB0 HLT0 HDT0 Hlfc15 Hdfc15 HSB HSS HSP HAS HAP HTAB HSLT HSDT HALT HADT HSPH HSP47 P10 P11 P12 P2 P1
    HRI HRF HRS HRSs HRP HRPs HRTAB HRLTs HRDTs HRLT HRDT.
  assert (HH : CompressBlk6a_1.CBHa F mem0 mem S p PBL ds ra sp LT DT lfc ldl dfc ddl RNG) by (constructor; assumption).
  unfold A6A_COMPRESS_BLOCK.
  replace (zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_compress_block) with ((waddr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_compress_block) : word) by (apply bv_eq; reflexivity).
  exact (compress_block_runA F mem0 mem S p PBL ds ra sp LT DT lfc ldl dfc ddl RNG HH regs P10 P11 P12 P2 P1).
Qed.

End FXG.
