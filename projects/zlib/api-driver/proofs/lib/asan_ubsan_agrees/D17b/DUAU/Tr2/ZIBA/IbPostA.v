(*            (shared C5               , rules                ):                             ,                 11-15 text                          (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*     (          P1,               ): the 11-15 decimal address literals named in          's ASan r2 forms (AddrAU names;
   addr! = Lib.AddrEval, the value as a literal): image range img_lo / img_hi, A_SHGOT / A_SHVAR, img_hi / 8, the order table
   d_inflateBack__order; values (u16 bounds, loop bounds, FAKESZ / 8) are kept. *)
(* unit-d (Both/ layer,           ;             's        "yours"): the both image's twin of           's ASan               What changes: the both texts' paths (                        and the Requires); the image's top         (        ; ASan         ); the save area 608 (IbCtx6a.IB_SAVE; ASan 576) in the frame-base bounds; the entry's frame write range (FA, 504) (                          ; ASan 472). The template's header follows. *)
(*            (ZIB_A, the post's memory,           ): the statement's post (DUA/Zi/ZiBackStmtA.ib_postA) from the
   memories of the call's phases, with the arithmetic kept out of IbTopA's large context. Two keep facts along the
   call: KA (ka_chain), every address outside the call's writes [ib_big] (the stack from the callees' bottom to sp
   and its shadow, the fake region and its shadow, `next`'s frame, its shadow and its slot flag, the four objects) is
   the caller's; KB (kb_chain), the live blocks' bytes and the live fake frames' shadow outside the bytes the call
   writes in its objects are the caller's. From them: the stack's shadow (post_stk, the callees' part zero at both
   ends), the frame rule (post_frame), the z_stream (post_strm), the window (post_win), the ctx (post_ctx); and the
   model's side of the post (post_out). *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface InflateState InfBack InfBackO.
Import -(notations) ZIface InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame Cells Mem Step.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanCtrl AsanEmbed Prelim.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AFake_iface. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AMalloc_iface. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABytes.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require LibRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require ZiBackStmtA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require ShadowE1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require FrameA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require MemRel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require ZArmsGen. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require KitFacts. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ArmStmtA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require IbStk6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ZIBA Require IbPostKitA.
Import ListNotations.
Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Module ZB := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.ZiBackStmtA.
#[local] Abbreviation mem := (word -> option byte).

(* a separation kept out of lia's sight; kill names one or two at a time *)
Definition hidt (P : Prop) : Prop := P.
Ltac hide_t := repeat match goal with
  | H : ?A \/ ?B |- _ => change (hidt (A \/ B)) in H
  | H : ~ ?A |- _ => change (hidt (~ A)) in H
  end.
Ltac kill := first [ lia | match goal with N : hidt _ |- _ => unfold hidt in N; lia end
                         | match goal with N : hidt _, N' : hidt _ |- _ => unfold hidt in N, N'; lia end ].
(* a goal ~ (a disjunction of ranges): one range at a time *)
Ltac kill_not := try unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FrameA.fake_out, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StackA.stk_out; cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.in_franges app];
  let D := fresh "D" in intros D; repeat (destruct D as [D|D]; [kill|]);
  match type of D with False => destruct D | _ => kill end.
(* ~ (A \/ B \/ ... \/ False) as one hidden negation per range *)
Ltac split_not H :=
  match type of H with
  | ~ (?A \/ ?B) =>
      let N := fresh "N" in assert (N : hidt (~ A)) by exact (fun D => H (or_introl D));
      let H' := fresh "H" in assert (H' : ~ B) by exact (fun D => H (or_intror D));
      clear H; split_not H'
  | ~ False => clear H
  end.

(** the kit: a shadow byte's granule, an aligned range's shadow length, a zero shadow byte off the image *)
Lemma sh_rng : forall x, 8 * (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of x - 2147450880) <= x < 8 * (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of x - 2147450880) + 8.
Proof. intros x. unfold shadow_of, SHB. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia. Qed.

Lemma nshz_al8 : forall k n, 0 <= k -> 0 < n -> Z.of_nat (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.nshz (8 * k) (8 * n)) = n.
Proof.
  intros k n Hk Hn. unfold nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
  rewrite Z2Nat.id by (Z.div_mod_to_equations; lia). Z.div_mod_to_equations. lia.
Qed.

Lemma mod_ex : forall x d, 0 < d -> x mod d = 0 -> exists k, x = d * k.
Proof. intros x d Hd H. exists (x / d). Z.div_mod_to_equations. lia. Qed.

Lemma fake_al : forall L, exists k, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_fake L = 4096 * k.
Proof. intros L. unfold ABase.al_fake. eexists. reflexivity. Qed.

Lemma in_dec : forall lo hi x : Z, (lo <= x < hi) \/ ~ (lo <= x < hi).
Proof. intros. lia. Qed.

Lemma shad_shadow : forall t, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shad t = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of t.
Proof.
  intros t. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shad,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.ASHOFF, shadow_of, SHB. lia.
Qed.

Lemma shz0_byte : forall (m : mem) P len x, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m P len ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of P <= x < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of P + Z.of_nat (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.nshz P len) -> 2147450880 <= x ->
  m (Z_to_bv 64 x) = Some (Z_to_bv 8 0).
Proof.
  intros m P len x H Hx HX. unfold shz0, u8ro in H. destruct H as (H0 & H1 & H).
  rewrite repeat_length in H1, H.
  pose proof (H (Z.to_nat (x - shadow_of P)) ltac:(lia)) as B.
  rewrite nth_error_repeat in B by lia.
  replace (shadow_of P + Z.of_nat (Z.to_nat (x - shadow_of P))) with x in B by lia.
  rewrite ref_mrd_overlay in B by (rewrite wa_unsigned by lia; change AddrAU.img_hi with AddrAU.img_hi; lia).
  exact B.
Qed.

(** rw cells across a change that keeps their bytes and grows the writable memory *)
Lemma rw_cells_keep_pt : forall (m M : mem) A cs, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m A cs ->
  (forall i, (i < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cells_size cs)%nat -> M (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa (A + Z.of_nat i)) = m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa (A + Z.of_nat i))) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.wmono OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m M -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs M A cs.
Proof.
  intros m M A cs [[Hwf HB] HW] E WM. split; [split; [exact Hwf|]|].
  - destruct HB as (H0 & H1 & H). split; [exact H0|]. split; [exact H1|].
    intros i Hi. rewrite <- (H i Hi). unfold mrd. rewrite (E i); [reflexivity|].
    rewrite <- (cells_bytes_length cs Hwf). exact Hi.
  - exact (wr_at_transport psegs m M A _ HW WM).
Qed.

Lemma pzlength_slice0 : forall (a : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr) n, 0 <= n -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_slice a 0 n) = n.
Proof. intros a n Hn. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength, arr_slice. rewrite IbPostKitA.arr_slice_nat_lengthA. lia. Qed.

(** the model's side: the return code, out()'s counters after inf_leave, the window *)
Lemma post_out : forall b : @OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.bst OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ZArmsGen.ib_inst OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ZArmsGen.ib_outst, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBackO.bk_oinv b ->
  - 2 ^ 31 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_ret (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.back_leave OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ZArmsGen.ib_out b))) < 2 ^ 31
  /\ ZB.ibout_rngA (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_o (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.back_leave OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ZArmsGen.ib_out b))
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_len (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_window (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_s (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b))) = ZB.WIN_A
  /\ (forall j, 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_window (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_s (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b))) j < 256).
Proof.
  intros b OI. unfold InfBackO.bk_oinv in OI. cbv zeta in OI.
  destruct OI as (Ows & Olw & Ocnt & Oh & Owb & OLen & OSt & OL & ORet).
  split; [| split; [| split; [exact OLen | exact Owb]]].
  - unfold InfBack.back_leave. cbv zeta. destruct (_ <? _); [| exact ORet].
    destruct (ZArmsGen.ib_out _ _) as [o' stop].
    cbn [InfBack.b_w InfBack.set_ret wset_r w_r irset_ret ir_ret].
    destruct (stop && _); [unfold Z_BUF_ERROR; lia | exact ORet].
  - unfold ZB.ibout_rngA, InfBack.back_leave. cbv zeta.
    destruct (Z.ltb_spec (ir_left (w_r (InfBack.b_w b))) (is_wsize (w_s (InfBack.b_w b)))) as [Lt|Ge].
    + destruct (Ocnt Lt) as (Ot & Oca).
      unfold ZArmsGen.ib_out. cbv zeta.
      rewrite pzlength_slice0 by lia.
      pose proof (KitFacts.fnv_fold_range (arr_slice (is_window (w_s (InfBack.b_w b))) 0
                    (is_wsize (w_s (InfBack.b_w b)) - ir_left (w_r (InfBack.b_w b))))
                    (ZArmsGen.ibo_h (InfBack.b_o b)) Oh) as FH.
      unfold DslZlib.IB_OUT_MAX in *. unfold ZB.WIN_A.
      destruct (_ <? _); cbn [InfBack.b_o ZArmsGen.ibo_total ZArmsGen.ibo_calls ZArmsGen.ibo_stopped ZArmsGen.ibo_h];
        repeat split; try lia.
    + assert (EL0 : ir_left (w_r (InfBack.b_w b)) = is_wsize (w_s (InfBack.b_w b))) by lia.
      destruct (OL EL0) as (Ot & Oca). unfold DslZlib.IB_OUT_MAX in *. unfold ZB.WIN_A. repeat split; lia.
Qed.

Section PostA.
  Context {rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.runConstT}.

  (** the call's writes *)
  Definition ib_big (L : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.alayout) (SP FA F FL S pv cp w : Z) : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.franges :=
    [(FA - 16384, SP - FA + 16384); (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (FA - 16384), 2048); (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_fake L, 11571200);
     (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_fake L), 1446400); (F, 64); (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of F, 8); (FL, 1); (S, 7176); (pv, 112);
     (cp, 48); (w, 32768)].

  (** the layout the post reads: inflateBack's frame below sp, the fake region with `next`'s frame and its flag, the
      four objects in client memory *)
  Definition ib_lay (L : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.alayout) (SP FA F FL S pv cp w : Z) : Prop :=
    (SP - 608 - 31 <= FA <= SP - 608) /\ FA mod 32 = 0 /\ SP mod 16 = 0 /\ SP <= 2 ^ 47
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.ATOP + 4096 + 16384 <= FA
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_fake L) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_fake L + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.FAKESZ)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_fake L /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_fake L + 0xb09000 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.ATOP
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk F (F + 64) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_fake L <= F /\ F + 64 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_fake L + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.FAKESZ
    /\ F mod 64 = 0
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk FL (FL + 1) /\ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_fake L + 4096 <= FL < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_fake L + 36864)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng S 7176 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng pv 112 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng cp 48 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng w 32768.

  (** what a live block is: client memory below ATOP, apart from `next`'s frame and flag *)
  Definition blk_ok (LBk : list OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablock) (F FL : Z) : Prop :=
    forall b, In b LBk ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr b) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr b + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size b) /\ 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size b
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr b + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size b <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.ATOP
      /\ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr b + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size b <= F \/ F + 64 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr b)
      /\ (FL + 1 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr b \/ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr b + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size b <= FL).

  (** the live blocks' bytes and fake frames' shadow outside the call's object writes *)
  Definition kb_keep (LBk : list OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablock) (m M : mem) (S pv cp w : Z) : Prop :=
    forall a, 0 <= a < 2 ^ 64 ->
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.in_block LBk a \/ exists a', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.in_fake LBk a' /\ a = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of a') ->
      ~ (S <= a < S + 7176) -> ~ (pv <= a < pv + 56) -> ~ (cp + 12 <= a < cp + 36) -> ~ (cp + 40 <= a < cp + 48) ->
      ~ (w <= a < w + 32768) -> M (Z_to_bv 64 a) = m (Z_to_bv 64 a).

  Lemma ka_chain : forall (L : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.alayout) (m M1 M3 M4 M5 M6 M7 : mem) (SP FA F FL S pv cp w : Z),
    (forall x : word, ~ (FA <= bv_unsigned x < SP) ->
       ~ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.in_franges (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FrameA.fake_out L ++ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StackA.stk_out FA 4096) (bv_unsigned x) -> M1 x = m x) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.agree_out [(FA, 504); (F, 40); (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of F, 8); (pv + 48, 8); (S + 8, 8); (S + 76, 4)] M1 M3 ->
    (forall x : word, ~ (FA <= bv_unsigned x < SP) -> ~ (F + 32 <= bv_unsigned x < F + 40) ->
       ~ (FA - 16384 <= bv_unsigned x < FA) ->
       ~ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (FA - 16384) <= bv_unsigned x < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (FA - 16384) + Z.of_nat (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.nshz (FA - 16384) 16384)) ->
       ~ (S <= bv_unsigned x < S + 7176) -> ~ (pv <= bv_unsigned x < pv + 56) ->
       ~ ((cp + 12 <= bv_unsigned x < cp + 36) \/ (cp + 40 <= bv_unsigned x < cp + 48)) ->
       ~ (w <= bv_unsigned x < w + 32768) -> M4 x = M3 x) ->
    (forall x : word, ~ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.in_franges (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FrameA.fake_out L) (bv_unsigned x) ->
       ~ (FA <= bv_unsigned x < SP) -> ~ (F + 32 <= bv_unsigned x < F + 40) ->
       ~ (FA - 16384 <= bv_unsigned x < FA) ->
       ~ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (FA - 16384) <= bv_unsigned x < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (FA - 16384) + Z.of_nat (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.nshz (FA - 16384) 16384)) ->
       ~ (S <= bv_unsigned x < S + 7176) -> ~ (pv <= bv_unsigned x < pv + 56) ->
       ~ ((cp + 12 <= bv_unsigned x < cp + 36) \/ (cp + 40 <= bv_unsigned x < cp + 48)) ->
       ~ (w <= bv_unsigned x < w + 32768) -> M5 x = M4 x) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.agree_out [(FA - 16, 16); (cp + 16, 20); (cp + 40, 8); (pv, 12)] M5 M6 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.agree_out [(F, 8); (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of F, 8); (FL, 1)] M6 M7 ->
    ib_lay L SP FA F FL S pv cp w ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.agree_out (ib_big L SP FA F FL S pv cp w) m M7.
  Proof.
    intros L m M1 M3 M4 M5 M6 M7 SP FA F FL S pv cp w A1 A3 MF4 MF5 A6 A7 LY x Hx.
    destruct LY as (Fa1 & Fa2 & _ & _ & HQ & _).
    pose proof (@ATOP_lo rc) as ALo.
    destruct (mod_ex FA 32 ltac:(lia) Fa2) as (qa & Eqa).
    pose proof (sh_rng (FA - 16384)) as RA. pose proof (sh_rng (FA - 4096)) as RB.
    assert (E2048 : Z.of_nat (nshz (FA - 16384) 16384) = 2048).
    { replace (FA - 16384) with (8 * (4 * qa - 2048)) by lia. change 16384 with (8 * 2048). apply nshz_al8; lia. }
    assert (E512 : Z.of_nat (nshz (FA - 4096) 4096) = 512).
    { replace (FA - 4096) with (8 * (4 * qa - 512)) by lia. change 4096 with (8 * 512). apply nshz_al8; lia. }
    assert (EFK : AFake_iface.FAKESZ = 11571200) by reflexivity.
    assert (EKS : AFake_iface.FAKESZ / 8 = 1446400) by reflexivity.
    clear Fa2.
    unfold ib_big in Hx. cbn [MemRel.in_franges] in Hx. split_not Hx.
    rewrite (A7 x) by kill_not.
    rewrite (A6 x) by kill_not.
    rewrite (MF5 x) by kill_not.
    rewrite (MF4 x) by kill_not.
    rewrite (A3 x) by kill_not.
    apply A1; kill_not.
  Qed.

  Lemma kb_chain : forall (LBk : list OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablock) (L : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.alayout) (m M1 M3 M5 M6 M7 : mem)
      (SP FA F FL S pv cp w : Z),
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FrameA.fk_keep LBk m M1 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.agree_out [(FA, 504); (F, 40); (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of F, 8); (pv + 48, 8); (S + 8, 8); (S + 76, 4)] M1 M3 ->
    kb_keep LBk M3 M5 S pv cp w ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.agree_out [(FA - 16, 16); (cp + 16, 20); (cp + 40, 8); (pv, 12)] M5 M6 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.agree_out [(F, 8); (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of F, 8); (FL, 1)] M6 M7 ->
    blk_ok LBk F FL -> ib_lay L SP FA F FL S pv cp w ->
    kb_keep LBk m M7 S pv cp w.
  Proof.
    intros LBk L m M1 M3 M5 M6 M7 SP FA F FL S pv cp w FK A3 K5 A6 A7 HBL LY a Ha Hcl NS NZ NC1 NC2 NW.
    destruct LY as (_ & _ & _ & _ & HQ & _ & AF1 & AF2 & ABF & FI1 & FI2 & F64 & ABL & _).
    pose proof (@ATOP_lo rc) as ALo. pose proof (@ATOP_hi rc) as AHi.
    destruct (mod_ex F 64 ltac:(lia) F64) as (qf & Eqf). pose proof (sh_rng F) as RF.
    assert (UX : bv_unsigned (Z_to_bv 64 a) = a) by exact (wa_unsigned a Ha).
    unfold ABase.ablk, ABase.AIMG_HI, ABase.KLS, AFake_iface.FAKESZ in *.
    (* where a lies: below the frame, apart from `next`'s frame, its shadow and its flag *)
    assert (KF : a + 1 <= FA - 16 /\ (a + 1 <= F \/ F + 64 <= a) /\ (a + 1 <= shadow_of F \/ shadow_of F + 8 <= a)
                 /\ (a + 1 <= FL \/ FL + 1 <= a)).
    { destruct Hcl as [(b & Hb & B1 & B2) | (a' & (c & A & n & Hb & B1 & B2) & ->)].
      - pose proof (HBL b Hb) as (Bk & B3 & B4 & B5 & B6). unfold ABase.ablk, ABase.AIMG_HI, ABase.KLS in Bk.
        refine (conj _ (conj _ (conj _ _))).
        + clear - B2 B4 HQ. lia.
        + clear - B1 B2 B5. lia.
        + clear - B1 B2 Bk RF Eqf FI1 FI2 AF1 AF2 AHi. lia.
        + clear - B1 B2 B6. lia.
      - pose proof (HBL _ Hb) as (Bk & B3 & B4 & B5 & B6). cbn [ABase.ab_addr ABase.ab_size] in Bk, B3, B4, B5, B6.
        unfold ABase.ablk, ABase.AIMG_HI, ABase.KLS in Bk. pose proof (sh_rng a') as RS.
        refine (conj _ (conj _ (conj _ _))).
        + clear - RS B2 B4 HQ ALo. lia.
        + clear - RS B1 B2 Bk B4 AHi ABF. lia.
        + clear - RS RF Eqf B1 B2 B5. lia.
        + clear - RS B1 B2 Bk B4 AHi ABL. lia. }
    destruct KF as (K1 & K2 & K3 & K4).
    rewrite (A7 (Z_to_bv 64 a)) by (rewrite UX; cbn [MemRel.in_franges]; clear - K2 K3 K4; lia).
    rewrite (A6 (Z_to_bv 64 a)) by (rewrite UX; cbn [MemRel.in_franges]; clear - K1 NC1 NC2 NZ; lia).
    rewrite (K5 a Ha Hcl NS NZ NC1 NC2 NW).
    rewrite (A3 (Z_to_bv 64 a)) by (rewrite UX; cbn [MemRel.in_franges]; clear - K1 K2 K3 NZ NS; lia).
    exact (FK a Ha Hcl).
  Qed.

  (** the callees' shadow at the return: zero at the loop's end, kept by inf_leave and the epilogue *)
  Lemma shz_mid : forall (L : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.alayout) (M5 M6 M7 : mem) (SP FA F FL S pv cp w : Z),
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs M5 (FA - 16384) 16384 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.agree_out [(FA - 16, 16); (cp + 16, 20); (cp + 40, 8); (pv, 12)] M5 M6 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.agree_out [(F, 8); (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of F, 8); (FL, 1)] M6 M7 ->
    ib_lay L SP FA F FL S pv cp w ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs M7 (FA - 16384) 16384.
  Proof.
    intros L M5 M6 M7 SP FA F FL S pv cp w Z5 A6 A7 LY.
    destruct LY as (Fa1 & Fa2 & _ & SP47 & HQ & _ & AF1 & AF2 & ABF & FI1 & FI2 & F64 & ABL & _ & _ & AmZ & AmC & _).
    pose proof (@ATOP_lo rc) as ALo. pose proof (@ATOP_hi rc) as AHi.
    destruct (mod_ex FA 32 ltac:(lia) Fa2) as (qa & Eqa). destruct (mod_ex F 64 ltac:(lia) F64) as (qf & Eqf).
    pose proof (sh_rng (FA - 16384)) as RA. pose proof (sh_rng F) as RF.
    assert (E2048 : Z.of_nat (nshz (FA - 16384) 16384) = 2048).
    { replace (FA - 16384) with (8 * (4 * qa - 2048)) by lia. change 16384 with (8 * 2048). apply nshz_al8; lia. }
    clear Fa2 F64.
    unfold ABase.ablk, ABase.AIMG_HI, ABase.KLS, AFake_iface.FAKESZ, amem_rng, HIGHMEM_LO, SHB in *.
    hide_t.
    apply (ShadowE1.shz0_agree psegs _ M6 M7 _ _ A7); [| apply (ShadowE1.shz0_agree psegs _ M5 M6 _ _ A6); [| exact Z5]].
    - intros x Hx. kill_not.
    - intros x Hx. kill_not.
  Qed.

  (** the stack's shadow at the return: below and above the callees' part the caller's, the callees' part zero *)
  Lemma post_stk : forall (L : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.alayout) (m M7 : mem) (SP FA F FL S pv cp w : Z),
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.agree_out (ib_big L SP FA F FL S pv cp w) m M7 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (SP - 17024) 17024 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs M7 (FA - 16384) 16384 ->
    ib_lay L SP FA F FL S pv cp w ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StackA.stk_shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs M7 SP ZB.IB_STACK_A.
  Proof.
    intros L m M7 SP FA F FL S pv cp w KA Z0 Z7 LY.
    pose proof LY as (Fa1 & Fa2 & SP16 & SP47 & HQ & FKA & AF1 & AF2 & ABF & FI1 & FI2 & F64 & ABL & FLb
                      & AmS & AmZ & AmC & AmW).
    pose proof (@ATOP_lo rc) as ALo. pose proof (@ATOP_hi rc) as AHi.
    unfold stk_shz0, ZB.IB_STACK_A. change (640 + 16384) with 17024.
    destruct (mod_ex FA 32 ltac:(lia) Fa2) as (qa & Eqa). destruct (mod_ex F 64 ltac:(lia) F64) as (qf & Eqf).
    destruct (mod_ex SP 16 ltac:(lia) SP16) as (qs & Eqs). destruct (fake_al L) as (qk & Eqk).
    (* the three pieces, in granules: k1 below the callees' part, 2048 in it, k2 above *)
    assert (EK : exists k1 k2, FA - 16384 = SP - 17024 + 8 * k1 /\ SP = FA + 8 * k2 /\ 0 < k1 /\ 0 < k2)
      by (exists (4 * qa - 2 * qs + 80), (2 * qs - 4 * qa); lia).
    destruct EK as (k1 & k2 & EK1 & EK2 & K1p & K2p).
    assert (P8 : (SP - 17024) mod 8 = 0) by (rewrite Eqs; Z.div_mod_to_equations; lia).
    assert (FA8 : (FA - 16384) mod 8 = 0) by (rewrite Eqa; Z.div_mod_to_equations; lia).
    pose proof (sh_rng (FA - 16384)) as RA. pose proof (sh_rng (SP - 17024)) as RP. pose proof (sh_rng FA) as RFA.
    pose proof (sh_rng (ABase.al_fake L)) as RK. pose proof (sh_rng F) as RF.
    assert (Ek1 : Z.of_nat (nshz (SP - 17024) (8 * k1)) = k1).
    { replace (SP - 17024) with (8 * (2 * qs - 2128)) by lia. apply nshz_al8; lia. }
    assert (Ek2 : Z.of_nat (nshz FA (8 * k2)) = k2).
    { replace FA with (8 * (4 * qa)) by lia. apply nshz_al8; lia. }
    assert (E17 : 8 * (k1 + (2048 + k2)) = 17024) by lia.
    assert (Z0s : shz0 psegs m (SP - 17024) (8 * (k1 + (2048 + k2)))) by (rewrite E17; exact Z0).
    apply (IbStk6a.shz0_split m (SP - 17024) k1 (2048 + k2) P8 ltac:(lia) K1p ltac:(lia)) in Z0s as (ZA1 & ZA2).
    rewrite <- EK1 in ZA2.
    apply (IbStk6a.shz0_split m (FA - 16384) 2048 k2 FA8 ltac:(lia) ltac:(lia) K2p) in ZA2 as (_ & ZA3).
    replace (FA - 16384 + 8 * 2048) with FA in ZA3 by lia.
    clear Fa2 F64 SP16 Z0.
    unfold ABase.ablk, ABase.AIMG_HI, ABase.KLS, AFake_iface.FAKESZ, amem_rng, HIGHMEM_LO, SHB in *.
    hide_t.
    cut (shz0 psegs M7 (SP - 17024) (8 * (k1 + (2048 + k2)))); [intros G; rewrite E17 in G; exact G|].
    apply (IbStk6a.shz0_split M7 (SP - 17024) k1 (2048 + k2) P8 ltac:(lia) K1p ltac:(lia)). split.
    - apply (ShadowE1.shz0_agree psegs _ m M7 _ _ KA); [| exact ZA1].
      intros x Hx. unfold ib_big. kill_not.
    - rewrite <- EK1.
      apply (IbStk6a.shz0_split M7 (FA - 16384) 2048 k2 FA8 ltac:(lia) ltac:(lia) K2p). split; [exact Z7|].
      replace (FA - 16384 + 8 * 2048) with FA by lia.
      apply (ShadowE1.shz0_agree psegs _ m M7 _ _ KA); [| exact ZA3].
      intros x Hx. unfold ib_big. kill_not.
  Qed.

  (** the frame rule *)
  Lemma post_frame : forall (CI : list (Z * Z)) (L : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.alayout) (LBk : list OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablock) (m M7 : mem)
      (BM : N -> option (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr * Z * Z)) (ist : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.inflate_state) (SP FA F FL S pv cp w : Z),
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.agree_out (ib_big L SP FA F FL S pv cp w) m M7 -> kb_keep LBk m M7 S pv cp w -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.wmono OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m M7 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (SP - 17024) 17024 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StackA.stk_shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs M7 SP ZB.IB_STACK_A ->
    (forall iv, In iv CI -> 0 <= fst iv /\ snd iv <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI) ->
    blk_ok LBk F FL ->
    (forall a, S <= a < S + 7176 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.fp_blksA BM (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.inf_blksA ist) a) ->
    ib_lay L SP FA F FL S pv cp w ->
    forall a, 0 <= a < 2 ^ 64 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aclient_addr CI LBk SP a -> ~ ZB.zbXA BM pv cp w ist a ->
      M7 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa a) = m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa a) /\ (wview OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa a) <> None -> wview OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs M7 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa a) <> None).
  Proof.
    intros CI L LBk m M7 BM ist SP FA F FL S pv cp w KA KB WM Z0 Z7 HCI HBL SFB LY a Ha Hcl Hz.
    split; [| exact (WM (wa a))].
    unfold stk_shz0, ZB.IB_STACK_A in Z7. change (640 + 16384) with 17024 in Z7.
    unfold ZB.zbXA, LibRepA.fp_strmA, ZB.IBC_SIZE_A, ZB.WIN_A in Hz.
    assert (NS : ~ (S <= a < S + 7176)) by (intros H; apply Hz; right; right; right; exact (SFB a H)).
    assert (NZ : ~ (pv <= a < pv + 112)) by (intros H; apply Hz; left; exact H).
    assert (NC : ~ (cp <= a < cp + 48)) by (intros H; apply Hz; right; left; exact H).
    assert (NW : ~ (w <= a < w + 32768)) by (intros H; apply Hz; right; right; left; exact H).
    assert (NZ' : ~ (pv <= a < pv + 56)) by (intros H; apply NZ; lia).
    assert (NC1 : ~ (cp + 12 <= a < cp + 36)) by (intros H; apply NC; lia).
    assert (NC2 : ~ (cp + 40 <= a < cp + 48)) by (intros H; apply NC; lia).
    clear Hz SFB. hide_t.
    pose proof LY as (Fa1 & Fa2 & SP16 & SP47 & HQ & FKA & AF1 & AF2 & ABF & FI1 & FI2 & F64 & ABL & FLb
                      & AmS & AmZ & AmC & AmW).
    pose proof (@ATOP_lo rc) as ALo. pose proof (@ATOP_hi rc) as AHi.
    destruct (mod_ex FA 32 ltac:(lia) Fa2) as (qa & Eqa). destruct (mod_ex F 64 ltac:(lia) F64) as (qf & Eqf).
    destruct (mod_ex SP 16 ltac:(lia) SP16) as (qs & Eqs). destruct (fake_al L) as (qk & Eqk).
    pose proof (sh_rng (FA - 16384)) as RA. pose proof (sh_rng (SP - 17024)) as RP.
    pose proof (sh_rng (ABase.al_fake L)) as RK. pose proof (sh_rng F) as RF.
    assert (NP : Z.of_nat (nshz (SP - 17024) 17024) = 2128).
    { replace (SP - 17024) with (8 * (2 * qs - 2128)) by lia. change 17024 with (8 * 2128). apply nshz_al8; lia. }
    clear Fa2 F64 SP16.
    unfold AMalloc_iface.aclient_addr in Hcl.
    destruct Hcl as [H | [(iv & Hiv & H1 & H2) | [H | (a' & Ha' & ->)]]].
    - (* at or above the caller's sp *)
      apply KA. rewrite wa_unsigned by lia.
      unfold ABase.ablk, ABase.AIMG_HI, ABase.KLS, AFake_iface.FAKESZ, amem_rng, HIGHMEM_LO, SHB in *. hide_t.
      unfold ib_big. kill_not.
    - (* a client image range *)
      apply KA. rewrite wa_unsigned by lia. pose proof (HCI iv Hiv) as (C1 & C2).
      unfold ABase.ablk, ABase.AIMG_HI, ABase.KLS, AFake_iface.FAKESZ, amem_rng, HIGHMEM_LO, SHB in *. hide_t.
      unfold ib_big. kill_not.
    - (* a live block: KB *)
      exact (KB a Ha (or_introl H) NS NZ' NC1 NC2 NW).
    - rewrite shad_shadow in Ha |- *. pose proof (sh_rng a') as RS.
      destruct Ha' as [H | [(iv & Hiv & H1 & H2) | Hf]].
      + (* the shadow of the stack or the high heap: the callees' part zero at both ends *)
        destruct (in_dec (shadow_of (SP - 17024)) (shadow_of (SP - 17024) + Z.of_nat (nshz (SP - 17024) 17024))
                    (shadow_of a')) as [IN | OUT].
        * unfold wa. rewrite (shz0_byte M7 (SP - 17024) 17024 _ Z7 IN ltac:(lia)).
          rewrite (shz0_byte m (SP - 17024) 17024 _ Z0 IN ltac:(lia)). reflexivity.
        * apply KA. rewrite wa_unsigned by lia.
          unfold ABase.ablk, ABase.AIMG_HI, ABase.KLS, AFake_iface.FAKESZ, amem_rng, HIGHMEM_LO, SHB in *. hide_t.
          unfold ib_big. kill_not.
      + (* the shadow of a client image range *)
        apply KA. rewrite wa_unsigned by lia. pose proof (HCI iv Hiv) as (C1 & C2).
        unfold ABase.ablk, ABase.AIMG_HI, ABase.KLS, AFake_iface.FAKESZ, amem_rng, HIGHMEM_LO, SHB in *. hide_t.
        unfold ib_big. kill_not.
      + (* the shadow of a live fake frame: KB *)
        pose proof Hf as (c & A & n & Hb & B1 & B2). pose proof (HBL _ Hb) as (Bk & _ & B4 & _).
        cbn [ABase.ab_addr ABase.ab_size] in Bk, B4.
        assert (A0 : AddrAU.img_hi <= A) by (unfold ABase.ablk, ABase.AIMG_HI in Bk; lia).
        unfold wa. apply KB; [exact Ha | right; exists a'; split; [exact Hf | reflexivity] | | | | |].
        all: unfold ABase.ablk, ABase.AIMG_HI, ABase.KLS, amem_rng, HIGHMEM_LO, SHB in *; hide_t; kill_not.
  Qed.

  (** the z_stream: its first 56 and last 24 bytes whatever they hold, the state and the hooks kept *)
  Lemma post_strm : forall (LBk : list OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablock) (m M7 : mem) (S pv cp w nin ain : Z) (j1 j2 j1' j2' : list byte),
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m pv (ZB.zstrm_back_in_cellsA nin ain j1 S j2) ->
    kb_keep LBk m M7 S pv cp w -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.wmono OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m M7 -> ZB.in_heap_listA LBk pv 112 ->
    (pv + 112 <= S \/ S + 7176 <= pv) -> (pv + 112 <= cp \/ cp + 48 <= pv) -> (pv + 112 <= w \/ w + 32768 <= pv) ->
    0 <= pv -> pv + 112 <= 2 ^ 64 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs M7 pv [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB 56 j1'] -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs M7 (pv + 88) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB 24 j2'] ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs M7 pv (ZB.zstrm_back_cellsA j1' S j2').
  Proof.
    intros LBk m M7 S pv cp w nin ain j1 j2 j1' j2' ZS KB WM (b & Hb & B1 & B2) DS DC DW P0 P1 J1 J2.
    unfold ZB.zstrm_back_in_cellsA in ZS.
    apply IbPostKitA.rw_split1A in ZS as (_ & ZS). apply IbPostKitA.rw_split1A in ZS as (_ & ZS).
    apply IbPostKitA.rw_split1A in ZS as (_ & ZS).
    apply (proj1 (ABytes.rw_cells_app _ _ _ [_; _; _; _] _)) in ZS as (ZM & _).
    apply (IbPostKitA.rw_atA _ _ (pv + 56)) in ZM; [| cbn; lia].
    pose proof (rw_cells_keep_pt m M7 (pv + 56) _ ZM) as ZM'.
    specialize (ZM' ltac:(intros i Hi; cbn in Hi; unfold wa;
                          apply KB; [lia | left; exists b; split; [exact Hb | lia] | lia | lia | lia | lia | lia]) WM).
    unfold ZB.zstrm_back_cellsA.
    apply IbPostKitA.rw_join1A; [exact J1|]. apply (IbPostKitA.rw_atA _ (pv + 56)); [cbn; lia|].
    apply (proj2 (ABytes.rw_cells_app _ _ _ [_; _; _; _] _)). split; [exact ZM'|].
    apply (IbPostKitA.rw_atA _ (pv + 88)); [cbn; lia | exact J2].
  Qed.

  (** the same with the z_stream's first 56 and last 24 bytes read off the writable memory *)
  Lemma post_strm_ex : forall (LBk : list OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablock) (m M7 : mem) (S pv cp w nin ain : Z) (j1 j2 : list byte),
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m pv (ZB.zstrm_back_in_cellsA nin ain j1 S j2) ->
    kb_keep LBk m M7 S pv cp w -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.wmono OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m M7 -> ZB.in_heap_listA LBk pv 112 ->
    (pv + 112 <= S \/ S + 7176 <= pv) -> (pv + 112 <= cp \/ cp + 48 <= pv) -> (pv + 112 <= w \/ w + 32768 <= pv) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng pv 112 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi <= pv ->
    exists j1' j2', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs M7 pv (ZB.zstrm_back_cellsA j1' S j2').
  Proof.
    intros LBk m M7 S pv cp w nin ain j1 j2 ZS KB WM PH DS DC DW PA PI.
    assert (P01 : 0 <= pv /\ pv + 112 <= 2 ^ 64) by (unfold amem_rng, SHB, HIGHMEM_LO in PA; lia).
    destruct P01 as (P0 & P1).
    pose proof ZS as (_ & ZW).
    assert (ZW7 : wr_at psegs M7 pv 112) by exact (wr_at_transport psegs m M7 pv _ ZW WM).
    destruct ZW7 as (ZW0 & ZW1 & ZW2).
    destruct (IbPostKitA.rw_cb_of_wviewA M7 pv 56 ltac:(lia) ltac:(cbn; lia) ltac:(right; lia)
                ltac:(intros a Ha; pose proof (ZW2 (a - pv) ltac:(cbn in Ha; lia)) as Q;
                      replace (pv + (a - pv)) with a in Q by lia; exact Q))
      as (j1' & J1).
    destruct (IbPostKitA.rw_cb_of_wviewA M7 (pv + 88) 24 ltac:(lia) ltac:(cbn; lia) ltac:(right; lia)
                ltac:(intros a Ha; pose proof (ZW2 (a - pv) ltac:(cbn in Ha; lia)) as Q;
                      replace (pv + (a - pv)) with a in Q by lia; exact Q))
      as (j2' & J2).
    exists j1', j2'. exact (post_strm LBk m M7 S pv cp w nin ain j1 j2 j1' j2' ZS KB WM PH DS DC DW P0 P1 J1 J2).
  Qed.

  (** the window: its bytes from the loop's end, kept by inf_leave and the epilogue *)
  Lemma post_win : forall (LBk : list OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablock) (L : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.alayout) (M5 M6 M7 : mem) (win : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr)
      (SP FA F FL S pv cp w : Z),
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs M5 w 1 1 32768 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get win) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.agree_out [(FA - 16, 16); (cp + 16, 20); (cp + 40, 8); (pv, 12)] M5 M6 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.agree_out [(F, 8); (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of F, 8); (FL, 1)] M6 M7 ->
    ZB.in_heap_listA LBk w 32768 -> blk_ok LBk F FL -> ib_lay L SP FA F FL S pv cp w ->
    (pv + 112 <= w \/ w + 32768 <= pv) -> (cp + 48 <= w \/ w + 32768 <= cp) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wr_at OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs M7 w 32768 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs M7 w [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB (Z.to_nat ZB.WIN_A) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Stdio.to_bytes (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_slice win 0 ZB.WIN_A))].
  Proof.
    intros LBk L M5 M6 M7 win SP FA F FL S pv cp w C5 A6 A7 (b & Hb & B1 & B2) HBL LY DZ DC WW.
    pose proof (HBL b Hb) as (_ & B3 & B4 & B5 & B6).
    destruct LY as (_ & _ & _ & _ & HQ & _ & AF1 & AF2 & ABF & FI1 & FI2 & F64 & ABL & _ & _ & _ & _ & AmW).
    pose proof (@ATOP_lo rc) as ALo. pose proof (@ATOP_hi rc) as AHi. pose proof (sh_rng F) as RF.
    pose proof WW as (W0 & W1 & _).
    unfold ZB.WIN_A. split; [| exact WW]. split.
    - cbn [cells_wf cell_wf]. split; [| exact I]. unfold to_bytes, arr_slice.
      rewrite length_map, IbPostKitA.arr_slice_nat_lengthA. reflexivity.
    - cbn [cells_bytes cbytes]. rewrite app_nil_r.
      apply (IbPostKitA.cells1_bytes_atA M7 w 32768 _ 32768); [| lia | lia | lia].
      unfold ABase.ablk, ABase.AIMG_HI, ABase.KLS, AFake_iface.FAKESZ, amem_rng, HIGHMEM_LO, SHB in *. hide_t.
      eapply (MemRel.cells_agree_out psegs _ M6 M7); [exact A7 | | lia | lia | lia | ].
      + intros x Hx. kill_not.
      + eapply (MemRel.cells_agree_out psegs _ M5 M6); [exact A6 | | lia | lia | lia | exact C5].
        intros x Hx. kill_not.
  Qed.

  (** the ctx: in / in_n / served from the loop's end, out()'s counters from inf_leave, the pad the caller's *)
  Lemma post_ctx : forall (LBk : list OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablock) (L : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.alayout) (m M5 M6 M7 : mem) (SP FA F FL S pv cp w : Z)
      (inp : Z) (ic : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ZArmsGen.ib_inst) (oc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ZArmsGen.ib_outst) (pad : word) (n0 f0 t c s h : Z),
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m cp (ZB.ibctx_cellsA inp ic oc pad) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs M5 cp 8 inp -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs M5 (cp + 8) 4 n0 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs M5 (cp + 12) 4 f0 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs M6 (cp + 16) 8 t -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs M6 (cp + 24) 8 c -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs M6 (cp + 32) 4 s ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs M6 (cp + 40) 8 h ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.agree_out [(FA - 16, 16); (cp + 16, 20); (cp + 40, 8); (pv, 12)] M5 M6 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.agree_out [(F, 8); (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of F, 8); (FL, 1)] M6 M7 ->
    kb_keep LBk m M7 S pv cp w -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.wmono OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m M7 ->
    ZB.in_heap_listA LBk cp 48 -> blk_ok LBk F FL -> ib_lay L SP FA F FL S pv cp w ->
    (S + 7176 <= cp \/ cp + 48 <= S) -> (pv + 112 <= cp \/ cp + 48 <= pv) -> (cp + 48 <= w \/ w + 32768 <= cp) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs M7 cp [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (Z_to_bv 64 inp); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C4 (Z_to_bv 64 n0); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C4 (Z_to_bv 64 f0); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (Z_to_bv 64 t);
                          OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (Z_to_bv 64 c); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C4 (Z_to_bv 64 s); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C4 pad; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (Z_to_bv 64 h)].
  Proof.
    intros LBk L m M5 M6 M7 SP FA F FL S pv cp w inp ic oc pad n0 f0 t c s h CC CI0 CI8 CI12 Ct Cc Cs Ch A6 A7 KB WM
      (b & Hb & B1 & B2) HBL LY DS DZ DW.
    pose proof (HBL b Hb) as (_ & B3 & B4 & B5 & B6).
    destruct LY as (_ & _ & _ & _ & HQ & _ & AF1 & AF2 & ABF & FI1 & FI2 & F64 & ABL & _ & _ & _ & AmC & _).
    pose proof (@ATOP_lo rc) as ALo. pose proof (@ATOP_hi rc) as AHi. pose proof (sh_rng F) as RF.
    unfold ZB.ibctx_cellsA in CC. pose proof CC as (_ & WC).
    assert (WC7 : wr_at psegs M7 cp 48) by exact (wr_at_transport psegs m M7 cp _ WC WM).
    pose proof WC7 as (C0 & C1 & _).
    apply IbPostKitA.rw_split1A in CC as (_ & CC). apply IbPostKitA.rw_split1A in CC as (_ & CC).
    apply IbPostKitA.rw_split1A in CC as (_ & CC). apply IbPostKitA.rw_split1A in CC as (_ & CC).
    apply IbPostKitA.rw_split1A in CC as (_ & CC). apply IbPostKitA.rw_split1A in CC as (_ & CC).
    apply IbPostKitA.rw_split1A in CC as (CP & _).
    apply (IbPostKitA.rw_atA _ _ (cp + 36)) in CP; [| cbn; lia].
    assert (CP' : rw_cells psegs M7 (cp + 36) [C4 pad]).
    { apply (rw_cells_keep_pt m M7 (cp + 36) _ CP); [| exact WM].
      intros i Hi. cbn in Hi. unfold wa.
      apply KB; [lia | left; exists b; split; [exact Hb | lia] | lia | lia | lia | lia | lia]. }
    unfold ABase.ablk, ABase.AIMG_HI, ABase.KLS, AFake_iface.FAKESZ, amem_rng, HIGHMEM_LO, SHB in *. hide_t.
    assert (T6 : forall a n v, MemRel.cell psegs M6 a n v -> cp <= a -> a + Z.of_nat n <= cp + 48 ->
                               MemRel.cell psegs M7 a n v).
    { intros a n v X K0 K1. eapply MemRel.cell_agree_out; [exact A7 | | lia | lia | exact X].
      intros x Hx. kill_not. }
    assert (T5 : forall a n v, MemRel.cell psegs M5 a n v -> cp <= a -> a + Z.of_nat n <= cp + 16 ->
                               MemRel.cell psegs M7 a n v).
    { intros a n v X K0 K1. apply T6; [| lia | lia]. eapply MemRel.cell_agree_out; [exact A6 | | lia | lia | exact X].
      intros x Hx. kill_not. }
    pose proof (IbPostKitA.wr_subA M7 cp 48 0 8 WC7 ltac:(lia) ltac:(lia) ltac:(lia)) as W0.
    rewrite Z.add_0_r in W0.
    apply IbPostKitA.rw_join1A; [apply IbPostKitA.rw8_ofA; [apply T5; [exact CI0 | lia | cbn; lia] | exact W0]|].
    apply (IbPostKitA.rw_atA _ (cp + 8)); [cbn; lia|].
    apply IbPostKitA.rw_join1A;
      [apply IbPostKitA.rw4_ofA;
         [apply T5; [exact CI8 | lia | cbn; lia] | exact (IbPostKitA.wr_subA M7 cp 48 8 4 WC7 ltac:(lia) ltac:(lia) ltac:(lia))]|].
    apply (IbPostKitA.rw_atA _ (cp + 12)); [cbn; lia|].
    apply IbPostKitA.rw_join1A;
      [apply IbPostKitA.rw4_ofA;
         [apply T5; [exact CI12 | lia | cbn; lia] | exact (IbPostKitA.wr_subA M7 cp 48 12 4 WC7 ltac:(lia) ltac:(lia) ltac:(lia))]|].
    apply (IbPostKitA.rw_atA _ (cp + 16)); [cbn; lia|].
    apply IbPostKitA.rw_join1A;
      [apply IbPostKitA.rw8_ofA;
         [apply T6; [exact Ct | lia | cbn; lia] | exact (IbPostKitA.wr_subA M7 cp 48 16 8 WC7 ltac:(lia) ltac:(lia) ltac:(lia))]|].
    apply (IbPostKitA.rw_atA _ (cp + 24)); [cbn; lia|].
    apply IbPostKitA.rw_join1A;
      [apply IbPostKitA.rw8_ofA;
         [apply T6; [exact Cc | lia | cbn; lia] | exact (IbPostKitA.wr_subA M7 cp 48 24 8 WC7 ltac:(lia) ltac:(lia) ltac:(lia))]|].
    apply (IbPostKitA.rw_atA _ (cp + 32)); [cbn; lia|].
    apply IbPostKitA.rw_join1A;
      [apply IbPostKitA.rw4_ofA;
         [apply T6; [exact Cs | lia | cbn; lia] | exact (IbPostKitA.wr_subA M7 cp 48 32 4 WC7 ltac:(lia) ltac:(lia) ltac:(lia))]|].
    apply (IbPostKitA.rw_atA _ (cp + 36)); [cbn; lia|].
    apply IbPostKitA.rw_join1A; [exact CP'|].
    apply (IbPostKitA.rw_atA _ (cp + 40)); [cbn; lia|].
    apply IbPostKitA.rw8_ofA;
      [apply T6; [exact Ch | lia | cbn; lia] | exact (IbPostKitA.wr_subA M7 cp 48 40 8 WC7 ltac:(lia) ltac:(lia) ltac:(lia))].
  Qed.
End PostA.
