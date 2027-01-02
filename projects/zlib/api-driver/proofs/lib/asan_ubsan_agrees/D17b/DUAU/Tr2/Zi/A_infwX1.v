(*            (shared C5               , rules                ):                            ,                 11-15 text                             (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* BOTH-image text Both/DUA/Zi/A_infwX1.v (b5 (                ), seat of             ,           ), handed in in
                           NOT BUILT when handed in. How it was made, in the words of its draft header:
   DRAFT (b5, seat of             ): a twin by conversion from today's template: Require lines and module paths of bound texts
   made by                     from the ASan template: Require lines, judged literals (            ), call return addresses (            ), line rules.
   pcs LEFT at their ASan value (no pairing yet): none.
   BOTH image (b5,           ): ONE NUMBER PAIR of the statement x_chain differs from the template's: inflate's save
   area is (sp - 672, 672) (the laid both InflCtx6a.IA_SAVE = 672 and InflA_En1a's change set); the ASan text had
   (sp - 640, 640). The other frame numbers are judged SAME (                               ). *)
(* reloc14 309148fc67d26783e3d534c8a1e621f1 *)
(* g-residue (inflate() G6 case R, EXT = A_infwJRx.infw_exitA,           ): the exit bridge's memory, part 1.
   - The epilogue's stores (InflA_Lv7a.lv_memEF: the retired-frame magic at NF, hbuf's shadow, the slot flag) as an
     agree_out over three ranges, growth, and the flag byte 0.
   - The whole call's writes, from the caller's memory m to the return memory m2, as one agree_out over [xbigA]: the
     stack from the callees' bottom to sp and its shadow, the fake region and its shadow, the state, the z_stream, the
     output written, the window (ZIB_A's IbPostA.ib_big for inflate). Built from the entry's agree_out
     (inf_entryA), the body's frame (InflA_CallF.bodyXA and the window) and the epilogue's.
   Separations stay hidden from lia and come back one or two at a time (IbPostA's hide / kill). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Mem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec CatExec SeqExec StoreOk.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2Expr MemRel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AFake_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require FrameA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require InflCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require InflMem6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require InflA_Lv7a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require InflA_CallF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_infwEntry.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_allocinjXF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require RtCellsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require IbRt6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require IbStk6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ZIBA Require IbPostA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ZIBA Require IbPostKitA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.   (*           port (   ): FAKESZ / 8 as addr! (AFake_iface.FAKESZ / 8) *)
Import ListNotations.
Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

#[local] Abbreviation mem := (word -> option byte).

(* a separation kept out of lia's sight; brought back one or two at a time (IbPostA's kit) *)
Definition hidx (P : Prop) : Prop := P.
Ltac hide_x := repeat match goal with
  | H : ?A \/ ?B |- _ => change (hidx (A \/ B)) in H
  | H : ~ ?A |- _ => change (hidx (~ A)) in H
  end.
Ltac kill_x := first [ lia | match goal with N : hidx _ |- _ => unfold hidx in N; lia end
                           | match goal with N : hidx _, N' : hidx _ |- _ => unfold hidx in N, N'; lia end ].
(* a goal ~ (a disjunction of ranges): one range at a time *)
Ltac kill_not_x := try unfold FrameA.fake_out, stk_out, A_infwEntry.fk_scrA; cbn [MemRel.in_franges app];
  let D := fresh "D" in intros D; repeat (destruct D as [D|D]; [kill_x|]);
  match type of D with False => destruct D | _ => kill_x end.
(* ~ (A \/ B \/ ... \/ False) as one hidden negation per range *)
Ltac split_not_x H :=
  match type of H with
  | ~ (?A \/ ?B) =>
      let N := fresh "N" in assert (N : hidx (~ A)) by exact (fun D => H (or_introl D));
      let H' := fresh "H" in assert (H' : ~ B) by exact (fun D => H (or_intror D));
      clear H; split_not_x H'
  | ~ False => clear H
  | ~ ?A => change (hidx (~ A)) in H
  end.

(** ** the epilogue's stores *)
Lemma lv_memEF_agree : forall (M : mem) (NF SH flagp : Z),
  0 <= NF -> NF + 8 <= 2 ^ 64 -> 0 <= SH -> SH + 8 <= 2 ^ 64 -> 0 <= flagp -> flagp + 1 <= 2 ^ 64 ->
  agree_out [(NF, 8); (SH, 8); (flagp, 1)] M (InflA_Lv7a.lv_memEF M NF SH flagp).
Proof.
  intros M NF SH flagp H1 H2 H3 H4 H5 H6. unfold InflA_Lv7a.lv_memEF.
  repeat (apply agree_out_wbytes;
          [| lia | rewrite Mem.length_Z_to_le_bytes; lia
           | intros x Hx; rewrite Mem.length_Z_to_le_bytes in Hx; cbn [in_franges]; lia]).
  apply agree_out_refl.
Qed.

Lemma lv_memEF_grows : forall (M : mem) (NF SH flagp : Z) (x : word),
  M x <> None -> InflA_Lv7a.lv_memEF M NF SH flagp x <> None.
Proof. intros M NF SH flagp x H. unfold InflA_Lv7a.lv_memEF. repeat apply wbytes_grows. exact H. Qed.

Lemma lv_memEF_flag : forall (M : mem) (NF SH flagp : Z), AddrAU.img_hi <= flagp < 2 ^ 63 ->
  InflA_Lv7a.lv_memEF M NF SH flagp (Z_to_bv 64 flagp) = Some (Z_to_bv 8 0).
Proof.
  intros M NF SH flagp Hf. unfold InflA_Lv7a.lv_memEF.
  apply (IbPostKitA.cell1_own _ flagp 0); [| exact Hf].
  apply (cell_write_same psegs). all: lia.
Qed.

(** ** the whole call's writes *)
Definition xbigA (L : ABase.alayout) (sp FA S pv outp put W WN : Z) : franges :=
  [(FA - 16384, sp - FA + 16384); (shadow_of (FA - 16384), 2048);
   (ABase.al_fake L, AFake_iface.FAKESZ); (shadow_of (ABase.al_fake L), AFake_iface.FAKESZ / 8);
   (S, 7176); (pv, 112); (outp, put); (W, WN)].

(** the layout the chain reads: inflate's frame below sp, the hbuf fake frame F and its slot flag in the fake region *)
Definition xlayA (L : ABase.alayout) (sp F flagp : Z) : Prop :=
  sp mod 16 = 0 /\ 17152 <= sp <= 2 ^ 47
  /\ ABase.al_fake L <= F /\ F + 64 <= ABase.al_fake L + AFake_iface.FAKESZ /\ F mod 64 = 0
  /\ ABase.al_fake L + 4096 <= flagp < ABase.al_fake L + 36864 /\ 0 <= ABase.al_fake L.

Lemma x_chain : forall (L : ABase.alayout) (m m' M' m2 : mem) (R0 : bvmap 5 word)
    (sp pv S inp outp W n ocap WN flush TOT0 F flagp put0 put1 : Z),
  let v := A_infwEntry.infw_cvA R0 sp pv S inp outp W n ocap WN flush TOT0 F L in
  agree_out ([(sp - 672, 672)] ++ FrameA.fake_out L ++ stk_out (InflCtx6a.fa_ofA sp) FrameA.SM_STK) m m' ->   (* BOTH: IA_SAVE = 672 *)
  (forall x : word, ~ InflA_CallF.bodyXA v put0 put1 (bv_unsigned x) -> ~ (W <= bv_unsigned x < W + WN) -> M' x = m' x) ->
  agree_out [(F, 8); (shadow_of F, 8); (flagp, 1)] M' m2 ->
  xlayA L sp F flagp -> 0 <= put0 ->
  agree_out (xbigA L sp (InflCtx6a.fa_ofA sp) S pv outp put1 W WN) m m2.
Proof.
  intros L m m' M' m2 R0 sp pv S inp outp W n ocap WN flush TOT0 F flagp put0 put1 v AE BF AG LY P0 x Hx.
  unfold xlayA in LY. destruct LY as (SP16 & SPr & F1 & F2 & F64 & FL & AF0).
  pose proof (InflMem6a.fa_ofA_bounds sp) as (Fa1 & Fa2). unfold InflCtx6a.IA_SAVE in Fa1.
  set (FA := InflCtx6a.fa_ofA sp) in *.
  destruct (IbPostA.mod_ex FA 32 ltac:(lia) Fa2) as (qa & Eqa).
  destruct (IbPostA.mod_ex F 64 ltac:(lia) F64) as (qf & Eqf).
  destruct (IbPostA.fake_al L) as (qk & Eqk).
  pose proof (IbPostA.sh_rng (FA - 16384)) as RA. pose proof (IbPostA.sh_rng (FA - 4096)) as RB.
  pose proof (IbPostA.sh_rng F) as RF. pose proof (IbPostA.sh_rng (ABase.al_fake L)) as RK.
  assert (E2048 : Z.of_nat (nshz (FA - 16384) 16384) = 2048).
  { replace (FA - 16384) with (8 * (4 * qa - 2048)) by lia. change 16384 with (8 * 2048).
    apply IbPostA.nshz_al8; lia. }
  assert (E512 : Z.of_nat (nshz (FA - 4096) 4096) = 512).
  { replace (FA - 4096) with (8 * (4 * qa - 512)) by lia. change 4096 with (8 * 512). apply IbPostA.nshz_al8; lia. }
  assert (EFK : AFake_iface.FAKESZ = 11571200) by reflexivity.
  assert (EKS : AFake_iface.FAKESZ / 8 = (addr! (AFake_iface.FAKESZ / 8))) by reflexivity.
  clear Fa2 F64 SP16.
  unfold xbigA in Hx. cbn [MemRel.in_franges] in Hx. split_not_x Hx.
  pose proof (bv_unsigned_in_range 64 x) as XR. change (bv_modulus 64) with (2 ^ 64) in XR.
  rewrite (AG x) by kill_not_x.
  rewrite (BF x).
  2:{ unfold InflA_CallF.bodyXA. subst v.
      cbn [A_infwEntry.infw_cvA InflCtx6a.ca_sp InflCtx6a.ca_NF InflCtx6a.ca_CSP InflCtx6a.ca_S InflCtx6a.ca_ZP
           InflCtx6a.ca_P0 InflCtx6a.ca_SCR].
      unfold InflCtx6a.IA_CSTK. fold FA. kill_not_x. }
  2:{ kill_not_x. }
  apply AE. unfold stk_out, FrameA.SM_STK. kill_not_x.
Qed.

(** the image is off the call's writes (a small context for lia) *)
Lemma x_img_off : forall (L : ABase.alayout) (sp S pv outp put W WN lo a : Z),
  AddrAU.img_lo <= a < AddrAU.img_hi -> HIGHMEM_LO <= lo -> lo + 17152 <= sp ->
  ABase.AIMG_HI <= ABase.al_fake L ->
  AddrAU.img_hi <= S -> AddrAU.img_hi <= pv -> AddrAU.img_hi <= outp -> (0 < WN -> AddrAU.img_hi <= W) ->
  ~ MemRel.in_franges (xbigA L sp (InflCtx6a.fa_ofA sp) S pv outp put W WN) a.
Proof.
  intros L sp S pv outp put W WN lo a Ha HL LS AF IS IP IO IW D.
  pose proof (InflMem6a.fa_ofA_bounds sp) as (Fa1 & _). unfold InflCtx6a.IA_SAVE in Fa1.
  pose proof (IbPostA.sh_rng (InflCtx6a.fa_ofA sp - 16384)) as RA.
  pose proof (IbPostA.sh_rng (ABase.al_fake L)) as RK.
  unfold xbigA in D. cbn [MemRel.in_franges] in D. unfold ABase.AIMG_HI, HIGHMEM_LO in *.
  destruct (Z_lt_le_dec 0 WN) as [HW|HW]; [pose proof (IW HW) |]; lia.
Qed.

(** ** the machine facts at the return memory *)
Lemma x_misc : forall (m M' m2 : mem) (lo sp F flagp : Z),
  agree_out [(F, 8); (shadow_of F, 8); (flagp, 1)] M' m2 ->
  (forall x : word, F <= bv_unsigned x < F + 8 -> M' x <> None) ->
  (forall x : word, shadow_of F <= bv_unsigned x < shadow_of F + 8 -> M' x <> None) ->
  (forall x : word, bv_unsigned x = flagp -> M' x <> None) ->
  AddrAU.img_hi <= F -> AddrAU.img_hi <= flagp ->
  Mem.mem_inv psegs M' -> RtCellsA.rt_cellsA M' ->
  stk psegs m lo sp -> AddrAU.img_hi <= lo -> (forall x, m x <> None -> m2 x <> None) ->
  Mem.mem_inv psegs m2 /\ RtCellsA.rt_cellsA m2 /\ stk psegs m2 lo sp.
Proof.
  intros m M' m2 lo sp F flagp AG MF MS ML IF IL MI RT ST IL0 GR.
  assert (SHF : AddrAU.img_hi <= shadow_of F).
  { (*           port (   ): AddrAU.img_hi parses to the AU value; the 11-15 `change AddrAU.img_hi with <11-15 img_hi>` steps go *)
    unfold shadow_of, SHB. rewrite Z.shiftr_div_pow2 by lia.
    change (2 ^ 3) with 8. pose proof (Z.div_pos F 8 ltac:(lia) ltac:(lia)). lia. }
  split; [| split].
  - apply (IbRt6a.mem_inv_agree _ M' m2 AG); [| exact MI].
    intros x Hx. cbn [in_franges] in Hx. destruct Hx as [H|[H|[H|[]]]]; [apply MF | apply MS | apply ML]; lia.
  - apply (IbRt6a.rt_cellsA_agree _ M' m2 AG); [| exact RT].
    intros x Hx Hin. cbn [in_franges] in Hin. lia.
  - exact (A_allocinjXF.stk_grow m m2 lo sp ST IL0 GR).
Qed.

Section Stz.
Context {rc : runConstT}.

(** the high shadow gap [SHB, HIGHMEM_LO) holds no client byte and no fake-region byte *)
Lemma gap_amem : forall a n y, amem_rng a n -> SHB <= y < HIGHMEM_LO -> ~ (a <= y < a + n).
Proof using .   (*           R-pin (            (b)): the list its proof uses *) intros a n y H Hy. unfold amem_rng, SHB, HIGHMEM_LO in *. lia. Qed.
Lemma gap_ablk : forall lo hi y, ABase.ablk lo hi -> SHB <= y < HIGHMEM_LO -> ~ (lo <= y < hi).
Proof using .   (*           R-pin (            (b)): the list its proof uses *) intros lo hi y H Hy. unfold ABase.ablk, ABase.AIMG_HI, ABase.KLS, SHB, HIGHMEM_LO in *. lia. Qed.

(** the fake region's place (AFake_iface.afake_geom's first conjuncts) *)
Definition fgeoA (L : ABase.alayout) : Prop :=
  ABase.ablk (ABase.al_fake L) (ABase.al_fake L + AFake_iface.FAKESZ) /\ ABase.al_fake L + AFake_iface.FAKESZ <= ATOP.

(* a write range of xbigA or of the epilogue that misses a shadow byte y of the stack window *)
Local Ltac xg AS AP AO AW FKB YG put WN :=
  cbn [in_franges]; let D := fresh "D" in intros D;
  repeat (destruct D as [D|D];
          [ first [ lia
                  | exact (gap_amem _ _ _ AS YG D) | exact (gap_amem _ _ _ AP YG D)
                  | exact (gap_ablk _ _ _ FKB YG D) | exact (gap_ablk _ _ _ FKB YG ltac:(lia))
                  | (assert (Hp : 0 < put) by lia; exact (gap_amem _ _ _ (AO Hp) YG D))
                  | (assert (Hw : 0 < WN) by lia; exact (gap_amem _ _ _ (AW Hw) YG D)) ] |]);
  try destruct D.

(** the stack window's shadow at the return: the callees' part zero at the loop's end and kept by the epilogue, the
    rest the caller's (IbPostA.post_stk for inflate) *)
Lemma x_stz : forall (L : ABase.alayout) (m M' m2 : mem) (sp lo F flagp S pv outp put W WN : Z),
  agree_out (xbigA L sp (InflCtx6a.fa_ofA sp) S pv outp put W WN) m m2 ->
  agree_out [(F, 8); (shadow_of F, 8); (flagp, 1)] M' m2 ->
  stk_shz0 psegs m sp 17152 -> shz0 psegs M' (InflCtx6a.fa_ofA sp - 16384) 16384 ->
  xlayA L sp F flagp -> fgeoA L -> ATOP + 4096 <= lo -> HIGHMEM_LO <= lo -> lo + 17152 <= sp ->
  amem_rng S 7176 -> amem_rng pv 112 -> (0 < put -> amem_rng outp put) -> (0 < WN -> amem_rng W WN) ->
  stk_shz0 psegs m2 sp 17152.
Proof using .   (*           R-pin (            (b)): the list its proof uses *)
  intros L m M' m2 sp lo F flagp S pv outp put W WN KA AG Z0 Z7 LY FG ALO HLO LOSP AS AP AO AW.
  unfold xlayA in LY. destruct LY as (SP16 & SPr & F1 & F2 & F64 & FL & AF0).
  destruct FG as (FKB & FKT).
  pose proof (InflMem6a.fa_ofA_bounds sp) as (Fa1 & Fa2). unfold InflCtx6a.IA_SAVE in Fa1.
  set (FA := InflCtx6a.fa_ofA sp) in *.
  destruct (IbPostA.mod_ex FA 32 ltac:(lia) Fa2) as (qa & Eqa).
  destruct (IbPostA.mod_ex sp 16 ltac:(lia) SP16) as (qs & Eqs).
  destruct (IbPostA.mod_ex F 64 ltac:(lia) F64) as (qf & Eqf).
  destruct (IbPostA.fake_al L) as (qk & Eqk).
  assert (EK : exists k1 k2, FA - 16384 = sp - 17152 + 8 * k1 /\ sp = FA + 8 * k2 /\ 0 < k1 /\ 0 < k2)
    by (exists (4 * qa - 2 * qs + 96), (2 * qs - 4 * qa); lia).
  destruct EK as (k1 & k2 & EK1 & EK2 & K1p & K2p).
  assert (P8 : (sp - 17152) mod 8 = 0) by (rewrite Eqs; Z.div_mod_to_equations; lia).
  assert (FA8 : (FA - 16384) mod 8 = 0) by (rewrite Eqa; Z.div_mod_to_equations; lia).
  pose proof (IbPostA.sh_rng (FA - 16384)) as RA. pose proof (IbPostA.sh_rng (sp - 17152)) as RP.
  pose proof (IbPostA.sh_rng FA) as RFA. pose proof (IbPostA.sh_rng (ABase.al_fake L)) as RK.
  pose proof (IbPostA.sh_rng F) as RF. pose proof (IbPostA.sh_rng sp) as RS.
  assert (Ek1 : Z.of_nat (nshz (sp - 17152) (8 * k1)) = k1).
  { replace (sp - 17152) with (8 * (2 * qs - 2144)) by lia. apply IbPostA.nshz_al8; lia. }
  assert (Ek2 : Z.of_nat (nshz FA (8 * k2)) = k2).
  { replace FA with (8 * (4 * qa)) by lia. apply IbPostA.nshz_al8; lia. }
  assert (E2048 : Z.of_nat (nshz (FA - 16384) 16384) = 2048).
  { replace (FA - 16384) with (8 * (4 * qa - 2048)) by lia. change 16384 with (8 * 2048).
    apply IbPostA.nshz_al8; lia. }
  assert (E17 : 8 * (k1 + (2048 + k2)) = 17152) by lia.
  assert (EKS : AFake_iface.FAKESZ = 11571200) by reflexivity.
  assert (EKS8 : AFake_iface.FAKESZ / 8 = (addr! (AFake_iface.FAKESZ / 8))) by reflexivity.
  unfold stk_shz0 in Z0 |- *.
  assert (Z0s : shz0 psegs m (sp - 17152) (8 * (k1 + (2048 + k2)))) by (rewrite E17; exact Z0).
  apply (IbStk6a.shz0_split m (sp - 17152) k1 (2048 + k2) P8 ltac:(lia) K1p ltac:(lia)) in Z0s as (ZA1 & ZA2).
  rewrite <- EK1 in ZA2.
  apply (IbStk6a.shz0_split m (FA - 16384) 2048 k2 FA8 ltac:(lia) ltac:(lia) K2p) in ZA2 as (_ & ZA3).
  replace (FA - 16384 + 8 * 2048) with FA in ZA3 by lia.
  (* every shadow byte of the stack window lies in the high shadow gap *)
  assert (GAP : forall y, shadow_of (sp - 17152) <= y < shadow_of sp -> SHB <= y < HIGHMEM_LO)
    by (intros y Hy; unfold SHB, HIGHMEM_LO in *; lia).
  clear Fa2 F64 SP16 Z0.
  cut (shz0 psegs m2 (sp - 17152) (8 * (k1 + (2048 + k2)))); [intros G; rewrite E17 in G; exact G|].
  apply (IbStk6a.shz0_split m2 (sp - 17152) k1 (2048 + k2) P8 ltac:(lia) K1p ltac:(lia)). split.
  - apply (ShadowE1.shz0_agree psegs _ m m2 _ _ KA); [| exact ZA1].
    intros y Hy. rewrite Ek1 in Hy. assert (YG : SHB <= y < HIGHMEM_LO) by (apply GAP; lia).
    unfold xbigA. xg AS AP AO AW FKB YG put WN.
  - rewrite <- EK1.
    apply (IbStk6a.shz0_split m2 (FA - 16384) 2048 k2 FA8 ltac:(lia) ltac:(lia) K2p). split.
    + change (8 * 2048) with 16384.
      apply (ShadowE1.shz0_agree psegs _ M' m2 _ _ AG); [| exact Z7].
      intros y Hy. rewrite E2048 in Hy. assert (YG : SHB <= y < HIGHMEM_LO) by (apply GAP; lia).
      xg AS AP AO AW FKB YG put WN.
    + replace (FA - 16384 + 8 * 2048) with FA by lia.
      apply (ShadowE1.shz0_agree psegs _ m m2 _ _ KA); [| exact ZA3].
      intros y Hy. rewrite Ek2 in Hy. assert (YG : SHB <= y < HIGHMEM_LO) by (apply GAP; lia).
      unfold xbigA. xg AS AP AO AW FKB YG put WN.
Qed.
End Stz.
