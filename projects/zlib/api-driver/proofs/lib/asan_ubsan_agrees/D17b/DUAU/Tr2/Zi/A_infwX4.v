(*            (shared C5               , rules                ):                            ,                 11-15 text                             (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* BOTH-image text Both/DUA/Zi/A_infwX4.v (b5 (                ), seat of             ,           ), handed in in
                           NOT BUILT when handed in. How it was made, in the words of its draft header:
   DRAFT (b5, seat of             ): a twin by conversion from today's template: Require lines and module paths of bound texts
   made by                     from the ASan template: Require lines, judged literals (            ), call return addresses (            ), line rules.
   pcs LEFT at their ASan value (no pairing yet): none *)
(* reloc14 492f6eefaf503b86067a49ab0e152b43 *)
(* g-residue (inflate() G6 case R, EXT = A_infwJRx.infw_exitA,           ): the exit bridge's frame rule (IbPostA's
   post_frame for inflate).
   - x_kb: a live block's byte, or a live fake frame's shadow byte, outside the stream's objects keeps its value from
     the caller's memory m to the return memory m2: stack_malloc's fk_keep (m to m'), the body's fk_keep_out (m' to
     M'), and the epilogue's three stores (M' to m2), which miss every live block (the hbuf frame is a block of its
     own; the slot flag is apart from every block, FFA).
   - x_frame: every client address outside infXA keeps its value: at or above sp and in the image by the whole call's
     agree_out [xbigA]; a live block or a live fake frame's shadow by x_kb; the stack window's shadow is zero at both
     ends; the rest of the high shadow and the image's shadow by [xbigA].
   - x_hbl: the live blocks' places, from AHEAP at m' (AI_block, the disjointness laws, FFA, FGEO). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame Cells Mem Step.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require FrameFlagA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require MemRel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AFake_iface. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require FrameA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require InflCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require InflMem6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_infwX1.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ZIBA Require IbPostA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.   (*           port (   ): FAKESZ / 8 as addr! (AFake_iface.FAKESZ / 8) *)
Import ListNotations.
Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation EPI F flagp := [(F, 8); (shadow_of F, 8); (flagp, 1)].

Section Fr.
Context {rc : runConstT}.

(** where a live block lies: off the image's shadow gap, below ATOP, apart from the hbuf frame and its slot flag *)
Definition hblA (LBk : list ABase.ablock) (F flagp : Z) : Prop :=
  forall b, In b LBk ->
    ABase.ablk (ABase.ab_addr b) (ABase.ab_addr b + ABase.ab_size b) /\ 0 <= ABase.ab_size b
    /\ ABase.ab_addr b + ABase.ab_size b <= ATOP
    /\ (ABase.ab_addr b + ABase.ab_size b <= F \/ F + 64 <= ABase.ab_addr b)
    /\ (flagp + 1 <= ABase.ab_addr b \/ ABase.ab_addr b + ABase.ab_size b <= flagp).

Lemma x_kb : forall (LBk : list ABase.ablock) (m m' M' m2 : mem) (S pv outp ocap W WN F flagp : Z),
  FrameA.fk_keep LBk m m' ->
  FrameA.fk_keep_out [(S, 7176); (pv, 112); (outp, ocap); (W, WN); (F, 64); (shadow_of F, 8)] LBk m' M' ->
  MemRel.agree_out (EPI F flagp) M' m2 ->
  F mod 64 = 0 -> ABase.ablk F (F + 64) -> ABase.ablk flagp (flagp + 1) -> hblA LBk F flagp ->
  forall a, 0 <= a < 2 ^ 64 ->
    (ABase.in_block LBk a \/ exists a', ABase.in_fake LBk a' /\ a = shadow_of a') ->
    ~ (S <= a < S + 7176) -> ~ (pv <= a < pv + 112) -> ~ (outp <= a < outp + ocap) -> ~ (W <= a < W + WN) ->
    m2 (Z_to_bv 64 a) = m (Z_to_bv 64 a).
Proof using .   (*           R-pin (            (b)): the list its proof uses *)
  intros LBk m m' M' m2 S pv outp ocap W WN F flagp K0 K1 AG F64 BF BL HBL a Ha Hcl NS NZ NO NW.
  assert (UX : bv_unsigned (Z_to_bv 64 a) = a) by exact (wa_unsigned a Ha).
  destruct (IbPostA.mod_ex F 64 ltac:(lia) F64) as (qf & Eqf). pose proof (IbPostA.sh_rng F) as RF.
  pose proof (@ATOP_hi rc) as AH.
  (* where a lies: off the hbuf frame, its shadow and its flag *)
  assert (KF : ~ (F <= a < F + 64) /\ ~ (shadow_of F <= a < shadow_of F + 8) /\ ~ (flagp <= a < flagp + 1)).
  { destruct Hcl as [(b & Hb & B1 & B2) | (a' & (c & A & n & Hb & B1 & B2) & ->)].
    - pose proof (HBL b Hb) as (Bk & _ & _ & B5 & B6).
      unfold ABase.ablk, ABase.AIMG_HI, ABase.KLS in Bk, BF. lia.
    - pose proof (HBL _ Hb) as (Bk & _ & _ & B5 & B6). cbn [ABase.ab_addr ABase.ab_size] in Bk, B5, B6.
      pose proof (IbPostA.sh_rng a') as RS.
      unfold ABase.ablk, ABase.AIMG_HI, ABase.KLS in Bk, BF, BL. lia. }
  destruct KF as (K2 & K3 & K4).
  rewrite (AG (Z_to_bv 64 a)) by (rewrite UX; cbn [MemRel.in_franges]; lia).
  rewrite (K1 a Ha) by (cbn [MemRel.in_franges]; lia || exact Hcl).
  exact (K0 a Ha Hcl).
Qed.

(** the frame rule *)
Lemma x_frame : forall (CI : list (Z * Z)) (LBk : list ABase.ablock) (L : ABase.alayout) (m m' M' m2 : mem)
    (OX : Z -> Prop) (sp lo F flagp S pv outp ocap put W WN : Z),
  MemRel.agree_out (A_infwX1.xbigA L sp (InflCtx6a.fa_ofA sp) S pv outp put W WN) m m2 ->
  FrameA.fk_keep LBk m m' ->
  FrameA.fk_keep_out [(S, 7176); (pv, 112); (outp, ocap); (W, WN); (F, 64); (shadow_of F, 8)] LBk m' M' ->
  MemRel.agree_out (EPI F flagp) M' m2 ->
  wmono psegs m m2 ->
  stk_shz0 psegs m sp 17152 -> stk_shz0 psegs m2 sp 17152 ->
  A_infwX1.xlayA L sp F flagp -> A_infwX1.fgeoA L -> ATOP + 4096 <= lo -> HIGHMEM_LO <= lo -> lo + 17152 <= sp ->
  ABase.ablk F (F + 64) -> ABase.ablk flagp (flagp + 1) -> hblA LBk F flagp ->
  (forall iv, In iv CI -> 0 <= fst iv /\ snd iv <= ABase.AIMG_HI) ->
  amem_rng S 7176 -> amem_rng pv 112 -> (0 < ocap -> amem_rng outp ocap) -> (0 < WN -> amem_rng W WN) ->
  0 <= put <= ocap ->
  (forall a, (S <= a < S + 7176) \/ (pv <= a < pv + 112) \/ (outp <= a < outp + ocap) \/ (W <= a < W + WN) -> OX a) ->
  forall a, 0 <= a < 2 ^ 64 -> AMalloc_iface.aclient_addr CI LBk sp a -> ~ OX a ->
    m2 (wa a) = m (wa a) /\ (wview psegs m (wa a) <> None -> wview psegs m2 (wa a) <> None).
Proof using .   (*           R-pin (            (b)): the list its proof uses *)
  intros CI LBk L m m' M' m2 OX sp lo F flagp S pv outp ocap put W WN KA K0 K1 AG WM Z0 Z7 LY FG ALO HLO LOSP
    BF BL HBL HCI AS AP AO AW PC OBJ a Ha Hcl Hx.
  split; [| exact (WM (wa a))].
  assert (NS : ~ (S <= a < S + 7176)) by (intros H; apply Hx; apply OBJ; left; exact H).
  assert (NZ : ~ (pv <= a < pv + 112)) by (intros H; apply Hx; apply OBJ; right; left; exact H).
  assert (NO : ~ (outp <= a < outp + ocap)) by (intros H; apply Hx; apply OBJ; right; right; left; exact H).
  assert (NW : ~ (W <= a < W + WN)) by (intros H; apply Hx; apply OBJ; right; right; right; exact H).
  clear Hx OBJ.
  unfold A_infwX1.xlayA in LY. destruct LY as (SP16 & SPr & F1 & F2 & F64 & FL & AF0).
  destruct FG as (FKB & FKT).
  (* the objects' places, in hidden form *)
  assert (AO' : ocap <= 0 \/ amem_rng outp ocap) by (destruct (Z_lt_le_dec 0 ocap); [right; exact (AO l) | left; lia]).
  assert (AW' : WN <= 0 \/ amem_rng W WN) by (destruct (Z_lt_le_dec 0 WN); [right; exact (AW l) | left; lia]).
  clear AO AW.
  pose proof (InflMem6a.fa_ofA_bounds sp) as (Fa1 & Fa2). unfold InflCtx6a.IA_SAVE in Fa1.
  set (FA := InflCtx6a.fa_ofA sp) in *.
  pose proof (@ATOP_lo rc) as ALo. pose proof (@ATOP_hi rc) as AHi.
  destruct (IbPostA.mod_ex FA 32 ltac:(lia) Fa2) as (qa & Eqa). destruct (IbPostA.mod_ex F 64 ltac:(lia) F64) as (qf & Eqf).
  destruct (IbPostA.mod_ex sp 16 ltac:(lia) SP16) as (qs & Eqs). destruct (IbPostA.fake_al L) as (qk & Eqk).
  pose proof (IbPostA.sh_rng (FA - 16384)) as RA. pose proof (IbPostA.sh_rng (sp - 17152)) as RP.
  pose proof (IbPostA.sh_rng (ABase.al_fake L)) as RK. pose proof (IbPostA.sh_rng F) as RF.
  assert (NP : Z.of_nat (nshz (sp - 17152) 17152) = 2144).
  { replace (sp - 17152) with (8 * (2 * qs - 2144)) by lia. change 17152 with (8 * 2144). apply IbPostA.nshz_al8; lia. }
  assert (EKS : AFake_iface.FAKESZ = 11571200) by reflexivity.
  assert (EKS8 : AFake_iface.FAKESZ / 8 = (addr! (AFake_iface.FAKESZ / 8))) by reflexivity.
  unfold stk_shz0 in Z0, Z7.
  clear Fa2 SP16.
  unfold AMalloc_iface.aclient_addr in Hcl.
  destruct Hcl as [H | [(iv & Hiv & H1 & H2) | [H | (a' & Ha' & ->)]]].
  - (* at or above the caller's sp *)
    apply KA. rewrite wa_unsigned by lia.
    unfold ABase.ablk, ABase.AIMG_HI, ABase.KLS, amem_rng, HIGHMEM_LO, SHB in *. A_infwX1.hide_x.
    unfold A_infwX1.xbigA. A_infwX1.kill_not_x.
  - (* a client image range *)
    apply KA. rewrite wa_unsigned by lia. pose proof (HCI iv Hiv) as (C1 & C2).
    unfold ABase.ablk, ABase.AIMG_HI, ABase.KLS, amem_rng, HIGHMEM_LO, SHB in *. A_infwX1.hide_x.
    unfold A_infwX1.xbigA. A_infwX1.kill_not_x.
  - (* a live block *)
    exact (x_kb LBk m m' M' m2 S pv outp ocap W WN F flagp K0 K1 AG F64 BF BL HBL
             a Ha (or_introl H) NS NZ NO NW).
  - rewrite IbPostA.shad_shadow in Ha |- *. pose proof (IbPostA.sh_rng a') as RS.
    destruct Ha' as [H | [(iv & Hiv & H1 & H2) | Hf]].
    + (* the shadow of the stack or the high heap: the stack window's part zero at both ends *)
      destruct (IbPostA.in_dec (shadow_of (sp - 17152)) (shadow_of (sp - 17152) + Z.of_nat (nshz (sp - 17152) 17152))
                  (shadow_of a')) as [IN | OUT].
      * unfold wa. rewrite (IbPostA.shz0_byte m2 (sp - 17152) 17152 _ Z7 IN ltac:(lia)).
        rewrite (IbPostA.shz0_byte m (sp - 17152) 17152 _ Z0 IN ltac:(lia)). reflexivity.
      * apply KA. rewrite wa_unsigned by lia.
        unfold ABase.ablk, ABase.AIMG_HI, ABase.KLS, amem_rng, HIGHMEM_LO, SHB in *. A_infwX1.hide_x.
        unfold A_infwX1.xbigA. A_infwX1.kill_not_x.
    + (* the shadow of a client image range *)
      apply KA. rewrite wa_unsigned by lia. pose proof (HCI iv Hiv) as (C1 & C2).
      unfold ABase.ablk, ABase.AIMG_HI, ABase.KLS, amem_rng, HIGHMEM_LO, SHB in *. A_infwX1.hide_x.
      unfold A_infwX1.xbigA. A_infwX1.kill_not_x.
    + (* the shadow of a live fake frame *)
      pose proof Hf as (c & A & n & Hb & B1 & B2). pose proof (HBL _ Hb) as (Bk & _ & B4 & _).
      cbn [ABase.ab_addr ABase.ab_size] in Bk, B4.
      unfold wa. apply (x_kb LBk m m' M' m2 S pv outp ocap W WN F flagp K0 K1 AG
                         F64 BF BL HBL); [exact Ha | right; exists a'; split; [exact Hf | reflexivity] | | | |].
      all: unfold ABase.ablk, ABase.AIMG_HI, ABase.KLS, amem_rng, HIGHMEM_LO, SHB in *; A_infwX1.hide_x; A_infwX1.kill_x.
Qed.
End Fr.
