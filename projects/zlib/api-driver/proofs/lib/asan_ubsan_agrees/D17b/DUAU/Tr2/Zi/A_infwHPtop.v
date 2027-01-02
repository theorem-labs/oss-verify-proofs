(*                      (lent reviewer for          ,                   ): AU SPEED EDITION of                              =          's AU port with the A twin's image-free proof / settings hunks (                                   ;                     PATH / IMAGE / header lines from the AU port, PROOF / SETTINGS from the A twin; no statement line changed); the AU side kept for the image-tied hunks at the twin's A l.41-42, A l.143-144; in the adopted A hunks the image values mapped to AU: 1486=1482, 4496=4528, AddrA.=AddrAU., DAImg.=DAUImg.. Unbuilt: for           to adopt, build and publish. *)
(*            (shared C5               , rules                ):                               ,                 11-15 text                                (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* BOTH-image text Both/DUA/Zi/A_infwHPtop.v (b5 (                ), seat of             ,           ), handed in in
                          NOT BUILT when handed in. How it was made, in the words of its draft header:
   DRAFT (b5, seat of             ): a twin by conversion from today's template: Require lines and module paths of bound texts
   made by                     from the ASan template: Require lines, judged literals (            ), call return addresses (            ), line rules.
   pcs LEFT at their ASan value (no pairing yet): none *)
(* reloc14 ac1f42c55a8220a20e0f9a989accfcaf *)
(* g-residue (inflate() on ASan, the G4 lift "rH" (c3),           /       ,           ): G4's heap fact A_infwHPA.HPI at
   __asan_stack_malloc_0's return memory, at the body's context (the tops' vB = A_infwK.icv_lbA (infw_cvA .. F L)
   (FKBo0 F :: L0): the hbuf frame F, the scratch ranges fk_scrA L F, the live blocks), from facts the tops hold.
   - HPI_ofA: the call's constants (A_infwHPA.hctxI) and itb_mem.
     - The heap and the hbuf frame come from inf_entryA's post; the stack from zi_hook_preA (ATOP + 4096 <= lo,
       lo + INFW_STACK_A <= sp <= al_top); the four objects' blocks from the tops' in_blocksA facts.
     - Two heap laws:          's frame_hb_a (a heap block lies apart from the fake region) and fake_flag_a (through
       A_infwX6.x_hbl, the blocks' places).
     - The fake region and its shadow lie apart from every range LMEMA reads (ia_fkapart): application memory against
       the fake region and the shadow window (djf_app / djf_sh).
     - inftrees.c's four static tables' shadows and the callees' stack shadow are premises at the memory itself; the
       tops carry them from the caller's glob_shzA (the           amendment) across the entry's change. *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require ZiRepA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_infwHJRe.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require FrameShA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require FrameFlagA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require FrameShAClient.   (*                                     (C): the one AU home of aclient_range_shadow (the DUA twin has it in FrameShA) *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AFake_iface. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import Callee6ia. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import Callee6iaF. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import ItRec6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflMem6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_ItBra.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require InflHdSA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require InflA_CallF. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require InflA_CallAh.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_infwStmt. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_infwEntry. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_infwX4. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_infwX6. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_infwHPA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.   (*           port: the table end as addr! (AddrAU.d_inflate_table__dext + 0x40) *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ArmStmtA.   (* LAST *)
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Local Notation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr.
Local Notation ablk3 := (aptrA * Z * Z)%type.
Local Notation FKBo0 F := (ABase.mkABlock (ABase.ABFake 0) F (AFake_iface.fk_fsize 0)).

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.
Context {rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.runConstT}.

(** ** The fake region and its shadow against application memory *)
(** an application range: low memory below the low shadow, or high memory below 2^47 *)
Definition appR (P n : Z) : Prop :=
  (0 <= P /\ P + n <= ABase.KLS) \/ (HIGHMEM_LO <= P /\ P + n <= 140737488355328).
(** a range apart from the fake region *)
Definition apartF (L : ABase.alayout) (P n : Z) : Prop :=
  P + n <= ABase.al_fake L \/ ABase.al_fake L + AFake_iface.FAKESZ <= P.

Lemma nshz_eqI : forall P len, 0 <= P -> 0 < len -> Z.of_nat (nshz P len) = (P + len - 1) / 8 - P / 8 + 1.
Proof using .   (*           R-pin (            (b)): the list its proof uses *)
  intros P len H0 H1. unfold nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
  rewrite Z2Nat.id; [reflexivity|]. Z.to_euclidean_division_equations; lia.
Qed.

Lemma djf_app : forall L P n, ABase.ablk (ABase.al_fake L) (ABase.al_fake L + AFake_iface.FAKESZ) ->
  appR P n -> apartF L P n -> disj_franges (fake_out L) P n.
Proof using .   (*           R-pin (            (b)): the list its proof uses *)
  intros L P n FK AP DJ x Hx Hin. unfold fake_out in Hin. cbn [in_franges] in Hin.
  rewrite ShadowSym.shadow_of_div in Hin. change (2 ^ 3) with 8 in Hin.
  pose proof (@ATOP_range rc) as HA. unfold ATOP_MIN, ATOP_MAX in HA.
  unfold appR, apartF, ABase.ablk, ABase.KLS, ABase.AIMG_HI, HIGHMEM_LO, AFake_iface.FAKESZ in *.
  destruct AP as [AP|AP]; destruct FK as [FK|FK]; destruct DJ as [DJ|DJ]; destruct Hin as [Hin|[Hin|[]]];
    Z.to_euclidean_division_equations; lia.
Qed.

Lemma djf_sh : forall L P n, ABase.ablk (ABase.al_fake L) (ABase.al_fake L + AFake_iface.FAKESZ) ->
  ABase.al_fake L mod 8 = 0 -> appR P n -> apartF L P n -> 0 < n ->
  disj_franges (fake_out L) (shadow_of P) (Z.of_nat (nshz P n)).
Proof using .   (*           R-pin (            (b)): the list its proof uses *)
  intros L P n FK F8 AP DJ Hn y Hy Hin.
  assert (P0 : 0 <= P) by (unfold appR, HIGHMEM_LO in AP; lia).
  rewrite nshz_eqI in Hy by lia. rewrite ShadowSym.shadow_of_div in Hy. change (2 ^ 3) with 8 in Hy.
  unfold fake_out in Hin. cbn [in_franges] in Hin. rewrite ShadowSym.shadow_of_div in Hin.
  change (2 ^ 3) with 8 in Hin.
  pose proof (@ATOP_range rc) as HA. unfold ATOP_MIN, ATOP_MAX in HA.
  unfold appR, apartF, ABase.ablk, ABase.KLS, ABase.AIMG_HI, HIGHMEM_LO, AFake_iface.FAKESZ in *.
  destruct AP as [AP|AP]; destruct FK as [FK|FK]; destruct DJ as [DJ|DJ]; destruct Hin as [Hin|[Hin|[]]];
    Z.to_euclidean_division_equations; lia.
Qed.

(** the callees' stack shadow writable, from its zero shadow (CMEMA's stk_shz0 over IA_CSTK) *)
Lemma stk_shw_ofA : forall (M : word -> option byte) CSP, StackA.stk_shz0 s6a_segs M CSP IA_CSTK ->
  CSP mod 8 = 0 -> HIGHMEM_LO <= CSP - IA_CSTK -> CSP <= 140737488355328 -> stk_shw s6a_segs M CSP ITSTK_a.
Proof using .   (*           R-pin (            (b)): the list its proof uses *)
  intros M CSP HS H8 HL HH. unfold StackA.stk_shz0, shz0, Arr.u8ro, Mem.bytes_at, s6a_segs in HS.
  destruct HS as (B0 & B1 & B).
  assert (ITS : ITSTK_a = 4528) by (unfold ITSTK_a, ITFR_a, Callee6a.AM_STK; reflexivity).
  assert (ECS : IA_CSTK = 16384) by reflexivity.
  rewrite ECS in B, B0, B1. unfold stk_shw, shw, Mem.wr_at, s6a_segs. rewrite ITS.
  pose proof (ShadowSym.shadow_of_div (CSP - 4528)) as E1. pose proof (ShadowSym.shadow_of_div (CSP - 16384)) as E2.
  change (2 ^ 3) with 8 in E1, E2. unfold HIGHMEM_LO in HL.
  rewrite nshz_eqI by lia.
  assert (N16 : nshz (CSP - 16384) 16384 = 2048%nat).
  { apply Nat2Z.inj. rewrite nshz_eqI by lia. Z.to_euclidean_division_equations; lia. }
  rewrite N16 in B. split; [lia|].
  split; [first [ (clear - E1 H8 HL HH ECS; Z.to_euclidean_division_equations; lia) | (Z.to_euclidean_division_equations; lia) ]|].
  intros i Hi.
  assert (Ej : shadow_of (CSP - 4528) + i = shadow_of (CSP - 16384) + Z.of_nat (Z.to_nat (1482 + i))).
  { rewrite Z2Nat.id by lia. rewrite E1, E2.
    first [ (clear - H8; Z.to_euclidean_division_equations; lia) | (Z.to_euclidean_division_equations; lia) ]. }
  rewrite Ej.
  assert (Hlen : (Z.to_nat (1482 + i) < length (repeat (Z_to_bv 8 0) 2048))%nat).
  { rewrite repeat_length. first [ (clear - Hi H8; Z.to_euclidean_division_equations; lia) | (Z.to_euclidean_division_equations; lia) ]. }
  pose proof (B _ Hlen) as Hm.
  (*                 Hm's read as an assert on its left side, not `rewrite nth_error_repeat in Hm` (2.1 s u: the pattern
     search through Hm) *)
  match type of Hm with ?L = _ => assert (Hm2 : L = Some (Z_to_bv 8 0))
    by (rewrite Hm; apply nth_error_repeat; first [ (clear - Hi H8; Z.to_euclidean_division_equations; lia) | (Z.to_euclidean_division_equations; lia) ]) end.
  clear Hm; rename Hm2 into Hm.
  assert (Ua : bv_unsigned (Mem.wa (shadow_of (CSP - 16384) + Z.of_nat (Z.to_nat (1482 + i))))
               = shadow_of (CSP - 16384) + Z.of_nat (Z.to_nat (1482 + i))).
  { apply Mem.wa_unsigned. rewrite Z2Nat.id by lia. rewrite E2.
    first [ (clear - HL HH Hi H8 ECS; Z.to_euclidean_division_equations; lia) | (Z.to_euclidean_division_equations; lia) ]. }
  assert (Hge : AddrAU.img_hi <= shadow_of (CSP - 16384) + Z.of_nat (Z.to_nat (1482 + i))).
  { rewrite Z2Nat.id by lia. rewrite E2.
    first [ (clear - HL HH Hi H8 ECS; Z.to_euclidean_division_equations; lia) | (Z.to_euclidean_division_equations; lia) ]. }
  rewrite DAUImg.ref_mrd_overlay in Hm by (rewrite Ua; right; exact Hge).
  rewrite DAUImg.ref_wview_overlay by (rewrite Ua; right; exact Hge).
  rewrite Hm. discriminate.
Qed.

(** inftrees.c's static tables' shadows lie apart from the entry's change (InflA_CallE's agree_out list) *)
Lemma tab_entry_apartA : forall L (sp : Z) P n, ABase.ablk (ABase.al_fake L) (ABase.al_fake L + AFake_iface.FAKESZ) ->
  ATOP + 4096 <= sp - 672 - 31 - 4096 -> AddrAU.d_inflate_table__lbase <= P -> P + n <= (addr! (AddrAU.d_inflate_table__dext + 0x40)) -> 0 < n ->
  disj_franges ([(sp - 672, 672)] ++ fake_out L ++ stk_out (fa_ofA sp) SM_STK) (shadow_of P) (Z.of_nat (nshz P n)).
Proof.
  intros L sp P n FK HS H1 H2 Hn x Hx Hin.
  pose proof (InflMem6a.fa_ofA_bounds sp) as ((Fa1 & Fa2) & Fa3). unfold IA_SAVE in *.
  pose proof (@ATOP_range rc) as HA. unfold ATOP_MIN, ATOP_MAX in HA.
  (*           port (   ,                 ): the bounds were the 11-15 shadow offsets of the tables (19032 / 19076);
     now the A twin's named form on AU *)
  assert (Hx' : 2147450880 + addr! (AddrAU.d_inflate_table__lbase / 8) <= x
                < 2147450880 + addr! ((AddrAU.d_inflate_table__dext + 0x40 - 1) / 8 + 1)).
  { rewrite nshz_eqI in Hx by lia. rewrite ShadowSym.shadow_of_div in Hx. change (2 ^ 3) with 8 in Hx.
    Z.to_euclidean_division_equations; lia. }
  unfold fake_out, stk_out, SM_STK in Hin. cbn [app in_franges] in Hin.
  rewrite !ShadowSym.shadow_of_div in Hin. change (2 ^ 3) with 8 in Hin.
  assert (Nst : Z.of_nat (nshz (fa_ofA sp - 4096) 4096) = 512).
  { rewrite nshz_eqI by lia. Z.to_euclidean_division_equations; lia. }
  rewrite Nst in Hin.
  unfold ABase.ablk, ABase.KLS, ABase.AIMG_HI, AFake_iface.FAKESZ in FK, Hin.
  destruct FK as [FK|FK]; destruct Hin as [Hin|[Hin|[Hin|[Hin|[Hin|[]]]]]]; Z.to_euclidean_division_equations; lia.
Qed.

(** a sub-range of an application range apart from the fake region is one too *)
Lemma app_sub : forall L P n a k, appR P n -> apartF L P n -> P <= a -> a + k <= P + n -> 0 <= k ->
  appR a k /\ apartF L a k.
Proof using .   (*           R-pin (            (b)): the list its proof uses *) intros L P n a k AP DJ H1 H2 H3. unfold appR, apartF in *. lia. Qed.

(** a grant of the caller's block map lies in a block of LB ++ LBL (A_infwX6.inblk_of_grant's in_blocksA twin) *)
Lemma inblocks_of_grantA : forall bl (LB LBL : list ablk3) hdr b P n,
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ZRepA.grant_atA hdr (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.bmapA bl LBL)
    b P n -> 0 <= hdr -> A_infwStmt.in_blocksA (LB ++ LBL) P n.
Proof.
  intros bl LB LBL hdr b P n (blk & Eb & EP & EN) H0. exists blk. split.
  - apply in_or_app. right. exact (A_infwX6.bmapA_InX _ _ _ _ Eb).
  - unfold ab3_addr, ab3_size. lia.
Qed.

(** the window: in its block, or not allocated (pointer 0, a length within CAR's bound) *)
Lemma win_okA : forall bl (LB LBL : list ablk3) hdr (s : inflate_state) S W pv,
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ZRepA.ogrant_atA hdr
    (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.bmapA bl LBL) (is_window_blk s) W (arr_len (is_window s)) ->
  0 <= hdr -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.ZiRepA.isk_invA s S W pv -> arr_len (is_window s) <= 32768 ->
  0 < arr_len (is_window s) ->
  A_infwStmt.in_blocksA (LB ++ LBL) W (arr_len (is_window s)) \/ (W = 0 /\ arr_len (is_window s) <= 32768).
Proof using .   (*           R-pin (            (b)): the list its proof uses *)
  intros bl LB LBL hdr s S W pv OG H0 IV W15 Hp. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ZRepA.ogrant_atA in OG.
  destruct (is_window_blk s) as [b|] eqn:Eb.
  - left. exact (inblocks_of_grantA bl LB LBL hdr b W _ OG H0).
  - right. split; [exact OG | exact W15].
Qed.

(** the header record's ranges at the entry's buffer addresses (A_infwHPA.hfp_ivlsA) lie in blocks of the list, from
    the DSL record's ranges in blocks of LB ++ LBL (the statement's head_rangesA premise) *)
Lemma hfp_inblkA : forall (HA : Z -> option Z) id hp (hd : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.GzHeader.gz_header)
    (hb : InflHdSA.hbufsA) (LB LBL : list ablk3) (FK : list ABase.ablock) F,
  HA id = Some hp -> A_infwHJRe.hb_ofA HA id hd hb ->
  (forall r, In r (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ZtRepA.head_rangesA HA (id, hd)) ->
     A_infwStmt.in_blocksA (LB ++ LBL) (fst r) (snd r)) ->
  Forall (fun iv => A_infwHPA.inblkI (FKBo0 F :: map to_ablock (LB ++ LBL) ++ FK) (fst iv) (snd iv - fst iv))
         (A_infwHPA.hfp_ivlsA hp hb hd).
Proof using .   (*           R-pin (            (b)): the list its proof uses *)
  intros HA id hp hd hb LB LBL FK F EH (BX & BN & BC) HR.
  assert (HR' : forall P n, In (P, n) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ZtRepA.head_rangesA HA (id, hd)) ->
                A_infwHPA.inblkI (FKBo0 F :: map to_ablock (LB ++ LBL) ++ FK) P n).
  { intros P n Hin. destruct (HR _ Hin) as (b & Hb & B1 & B2). exists (to_ablock b). split.
    - right. apply in_or_app. left. apply in_map. exact Hb.
    - destruct b as [[p A] k]. unfold to_ablock, ab3_addr, ab3_size in *.
      cbn [fst snd ABase.ab_addr ABase.ab_size] in *. lia. }
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ZtRepA.head_rangesA in HR'. cbv beta iota in HR'. rewrite EH in HR'.
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ZtRepA.obuf_ptrA in BX, BN, BC.
  unfold A_infwHPA.hfp_ivlsA, A_infwHPA.oivlA. constructor.
  - cbn [fst snd]. replace (hp + 80 - hp) with 80 by lia. apply HR'. left. reflexivity.
  - apply Forall_app. split; [|apply Forall_app; split].
    + destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.GzHeader.gzh_extra hd) as [l|] eqn:El; [|constructor].
      constructor; [|constructor]. cbn [fst snd]. unfold zlength.
      replace (InflHdSA.hba_x hb + Z.of_nat (length l) - InflHdSA.hba_x hb) with (Z.of_nat (length l)) by lia.
      apply HR'. apply in_or_app. right. apply in_or_app. left.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ZtRepA.obuf_rangeA. cbv beta iota in BX. rewrite BX. left. reflexivity.
    + destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.GzHeader.gzh_name hd) as [l|] eqn:El; [|constructor].
      constructor; [|constructor]. cbn [fst snd]. unfold zlength.
      replace (InflHdSA.hba_n hb + Z.of_nat (length l) - InflHdSA.hba_n hb) with (Z.of_nat (length l)) by lia.
      apply HR'. apply in_or_app. right. apply in_or_app. right. apply in_or_app. left.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ZtRepA.obuf_rangeA. cbv beta iota in BN. rewrite BN. left. reflexivity.
    + destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.GzHeader.gzh_comment hd) as [l|] eqn:El; [|constructor].
      constructor; [|constructor]. cbn [fst snd]. unfold zlength.
      replace (InflHdSA.hba_c hb + Z.of_nat (length l) - InflHdSA.hba_c hb) with (Z.of_nat (length l)) by lia.
      apply HR'. apply in_or_app. right. apply in_or_app. right. apply in_or_app. right.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ZtRepA.obuf_rangeA. cbv beta iota in BC. rewrite BC. left. reflexivity.
Qed.

Section HPtop.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AMallocIface.
  #[local] Abbreviation AHEAPa := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AHEAP AI).
  (**          's laws: a heap block lies apart from the fake region; the fake blocks' places (A_infwX6.x_hbl) *)
  Hypothesis FHB : FrameShA.frame_hb_a AI.
  Hypothesis FFA : FrameFlagA.fake_flag_a AI.

  (** a range in a block of LB ++ LBL: an application range apart from the fake region *)
  Lemma blk_okA : forall L RNG st (LB LBL : list ablk3) FK m F P n,
    AHEAPa L RNG st (FKBo0 F :: map to_ablock (LB ++ LBL) ++ FK) m ->
    ABase.ablk (ABase.al_fake L) (ABase.al_fake L + AFake_iface.FAKESZ) ->
    A_infwStmt.in_blocksA (LB ++ LBL) P n -> appR P n /\ apartF L P n.
  Proof using FHB FFA.
    intros L RNG st LB LBL FK m F P n HP FKB (b & Hb & B1 & B2).
    assert (Hin : In (to_ablock b) (FKBo0 F :: map to_ablock (LB ++ LBL) ++ FK)).
    { right. apply in_or_app. left. apply in_map. exact Hb. }
    assert (Hin' : In (to_ablock b) (map to_ablock (LB ++ LBL) ++ FK)).
    { apply in_or_app. left. apply in_map. exact Hb. }
    pose proof (A_infwX6.x_hbl AI FFA L RNG st _ m F HP FKB _ Hin') as (BK & _).
    destruct b as [[p A] k]. unfold to_ablock in Hin, BK. cbn [fst snd ABase.ab_addr ABase.ab_size] in Hin, BK.
    unfold ab3_addr, ab3_size in B1, B2. cbn [fst snd] in B1, B2.
    pose proof (FHB L RNG st _ m p A k HP Hin) as DJ.
    pose proof (@ATOP_range rc) as HA. unfold ATOP_MIN, ATOP_MAX in HA.
    unfold appR, apartF, ABase.ablk, ABase.KLS, ABase.AIMG_HI, HIGHMEM_LO in *.
    split; lia.
  Qed.

  (** ** HPI at __asan_stack_malloc_0's return memory, at the body's context *)
  Theorem HPI_ofA : forall (v : icvA) (RNG : footprint) (st : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.astate)
      (LB LBL : list ablk3) (FK : list ABase.ablock) (m' : word -> option byte) (lo : Z),
    ca_LB v = FKBo0 (ca_NF v) :: map to_ablock (LB ++ LBL) ++ FK ->
    ca_SCR v = A_infwEntry.fk_scrA (ca_L v) (ca_NF v) ->
    ca_CSP v = fa_ofA (ca_sp v) ->
    ictxA v ->
    AHEAPa (ca_L v) RNG st (ca_LB v) m' ->
    A_infwEntry.infw_fkokA (ca_L v) (ca_NF v) ->
    ABase.ablk (ABase.al_fake (ca_L v)) (ABase.al_fake (ca_L v) + AFake_iface.FAKESZ) ->
    ABase.al_fake (ca_L v) mod 8 = 0 ->
    AFake_iface.afake_rng (ca_L v) RNG ->
    getr (ca_R0 v) 4 = zw RATP_A ->
    ATOP + 4096 <= lo -> HIGHMEM_LO <= lo -> lo + A_infwStmt.INFW_STACK_A <= ca_sp v ->
    ca_sp v <= ABase.al_top (ca_L v) ->
    A_infwStmt.in_blocksA (LB ++ LBL) (ca_S v) 7176 -> A_infwStmt.in_blocksA (LB ++ LBL) (ca_ZP v) 112 ->
    (0 < ca_NI v -> A_infwStmt.in_blocksA (LB ++ LBL) (ca_I0 v) (ca_NI v)) ->
    (0 < ca_NO v -> A_infwStmt.in_blocksA (LB ++ LBL) (ca_P0 v) (ca_NO v)) ->
    (0 < ca_WN v -> A_infwStmt.in_blocksA (LB ++ LBL) (ca_WB v) (ca_WN v) \/ (ca_WB v = 0 /\ ca_WN v <= 32768)) ->
    shz s6a_segs m' AddrAU.d_inflate_table__lbase 62 -> shz s6a_segs m' AddrAU.d_inflate_table__lext 62 ->
    shz0 s6a_segs m' AddrAU.d_inflate_table__dbase 64 -> shz0 s6a_segs m' AddrAU.d_inflate_table__dext 64 ->
    stk_shw s6a_segs m' (ca_CSP v) ITSTK_a ->
    A_infwHPA.HPI AI v RNG m'.
  Proof using FHB FFA.
    intros v RNG st LB LBL FK m' lo ELB ESCR ECSP C HP FOK FKB F8 FPK R4 LO1 LO2 LO3 SPT BS BZ BI BO BW T1 T2 T3 T4 SW.
    pose proof (InflMem6a.fa_ofA_bounds (ca_sp v)) as ((Fa1 & Fa2) & Fa3).
    pose proof (@ATOP_range rc) as HA. unfold ATOP_MIN, ATOP_MAX in HA.
    pose proof (AMalloc_iface.AI_layout AI (ca_L v) RNG st _ m' HP) as (_ & _ & ATP & _).
    change (2 ^ 47) with 140737488355328 in ATP.
    assert (ECS : IA_CSTK = 16384) by reflexivity.
    unfold A_infwStmt.INFW_STACK_A, IA_SAVE in *.
    destruct FOK as (FO1 & FO2 & FO3 & FO4 & FO5).
    rewrite ELB in HP.
    (* the state and the z_stream *)
    pose proof (blk_okA (ca_L v) RNG st LB LBL FK m' (ca_NF v) _ _ HP FKB BS) as (AS & DS).
    pose proof (blk_okA (ca_L v) RNG st LB LBL FK m' (ca_NF v) _ _ HP FKB BZ) as (AZ & DZ).
    (* the stack *)
    assert (STK : forall a k, fa_ofA (ca_sp v) - IA_CSTK <= a -> a + k <= ca_sp v -> 0 <= k ->
                  appR a k /\ apartF (ca_L v) a k).
    { intros a k H1 H2 H3. unfold appR, apartF, HIGHMEM_LO, AFake_iface.FAKESZ in *.
      unfold ABase.ablk, ABase.KLS, ABase.AIMG_HI in FKB. split; lia. }
    split.
    - (* hctxI *)
      unfold A_infwHPA.hctxI. split; [|split; [exact FPK|split; [|split; [|split; [|split]]]]].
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
        * unfold apartF in DS. exact DS.
      + (* the scratch ranges cover the fake region but the hbuf frame's flag-pointer word *)
        rewrite ESCR. intros x Hx Hn. unfold fake_out in Hx. unfold A_infwEntry.fk_scrA. cbn [in_franges] in *.
        lia.
      + (* the fake region and its shadow lie apart from every range LMEMA reads *)
        intros a n Ha.
        destruct (Z_lt_le_dec 0 n) as [Hn|Hn]; [|intros x Hx; exfalso; lia].
        destruct Ha as [Ha|[Ha|[Ha|Ha]]].
        * unfold ia_rdn in Ha.
          destruct Ha as [Ha|[Ha|[Ha|[Ha|[Ha|[Ha|[Ha|[Ha|[]]]]]]]]].
          -- (* the image *)
             apply djf_app; [exact FKB| |]; unfold appR, apartF, ABase.KLS;
               unfold ABase.ablk, ABase.AIMG_HI in FKB; lia.
          -- (* inflate()'s frame *)
             unfold ia_frd in Ha.
             (* zlib 1.4: InflMem6a.ia_frd starts at FA + 8 (1.3.1: FA + 24) *)
             assert (Hr : fa_ofA (ca_sp v) + 8 <= a /\ a + n <= ca_sp v) by (clear -Ha Fa1 Fa2; lia).
             destruct (STK a n ltac:(clear -Hr ECS; lia) (proj2 Hr) ltac:(lia)) as (A1 & A2).
             exact (djf_app (ca_L v) a n FKB A1 A2).
          -- destruct (app_sub (ca_L v) _ _ a n AZ DZ ltac:(lia) ltac:(lia) ltac:(lia)) as (A1 & A2).
             exact (djf_app (ca_L v) a n FKB A1 A2).
          -- destruct (app_sub (ca_L v) _ _ a n AS DS ltac:(lia) ltac:(lia) ltac:(lia)) as (A1 & A2).
             exact (djf_app (ca_L v) a n FKB A1 A2).
          -- destruct (blk_okA (ca_L v) RNG st LB LBL FK m' (ca_NF v) _ _ HP FKB (BI ltac:(lia))) as (AI0 & DI0).
             destruct (app_sub (ca_L v) _ _ a n AI0 DI0 ltac:(lia) ltac:(lia) ltac:(lia)) as (A1 & A2).
             exact (djf_app (ca_L v) a n FKB A1 A2).
          -- destruct (blk_okA (ca_L v) RNG st LB LBL FK m' (ca_NF v) _ _ HP FKB (BO ltac:(lia))) as (AP0 & DP0).
             destruct (app_sub (ca_L v) _ _ a n AP0 DP0 ltac:(lia) ltac:(lia) ltac:(lia)) as (A1 & A2).
             exact (djf_app (ca_L v) a n FKB A1 A2).
          -- destruct (BW ltac:(lia)) as [BWb|(EW0 & EW15)].
             ++ destruct (blk_okA (ca_L v) RNG st LB LBL FK m' (ca_NF v) _ _ HP FKB BWb) as (AW0 & DW0).
                destruct (app_sub (ca_L v) _ _ a n AW0 DW0 ltac:(lia) ltac:(lia) ltac:(lia)) as (A1 & A2).
                exact (djf_app (ca_L v) a n FKB A1 A2).
             ++ (* no window block yet: the window pointer is 0 and its length small (image memory) *)
                apply djf_app; [exact FKB| |]; unfold appR, apartF, ABase.KLS;
                  unfold ABase.ablk, ABase.AIMG_HI in FKB; lia.
          -- (* the shadows of the four objects, the input, the output, the window and inflate.c's tables *)
             destruct Ha as (P & len & Hin & Hl & -> & ->). unfold ia_shz_rngs in Hin.
             assert (APP : appR P len /\ apartF (ca_L v) P len).
             { cbn [In] in Hin.
               destruct Hin as [E|[E|[E|[E|[E|[E|[E|[E|[]]]]]]]]]; injection E as <- <-.
               - exact (conj AZ DZ).
               - exact (conj AS DS).
               - exact (blk_okA (ca_L v) RNG st LB LBL FK m' (ca_NF v) _ _ HP FKB (BI Hl)).
               - exact (blk_okA (ca_L v) RNG st LB LBL FK m' (ca_NF v) _ _ HP FKB (BO Hl)).
               - destruct (BW Hl) as [BWb|(EW0 & EW15)];
                   [exact (blk_okA (ca_L v) RNG st LB LBL FK m' (ca_NF v) _ _ HP FKB BWb)|].
                 unfold appR, apartF, ABase.KLS. unfold ABase.ablk, ABase.AIMG_HI in FKB. split; lia.
               - unfold appR, apartF, IA_LENFIX, ABase.KLS. unfold ABase.ablk, ABase.AIMG_HI in FKB. split; lia.
               - unfold appR, apartF, IA_DISTFIX, ABase.KLS. unfold ABase.ablk, ABase.AIMG_HI in FKB. split; lia.
               - unfold appR, apartF, IA_ORDER, ABase.KLS. unfold ABase.ablk, ABase.AIMG_HI in FKB. split; lia. }
             destruct APP as (A1 & A2). exact (djf_sh (ca_L v) P len FKB F8 A1 A2 Hl).
        * destruct Ha as [H1 H2]. destruct (STK a n ltac:(lia) H2 ltac:(lia)) as (A1 & A2).
          exact (djf_app (ca_L v) a n FKB A1 A2).
        * destruct Ha as [-> ->]. rewrite ECSP.
          destruct (STK (fa_ofA (ca_sp v) - IA_CSTK) IA_CSTK ltac:(lia) ltac:(lia) ltac:(lia)) as (A1 & A2).
          exact (djf_app (ca_L v) _ _ FKB A1 A2).
        * destruct Ha as [-> ->]. rewrite ECSP.
          destruct (STK (fa_ofA (ca_sp v) - IA_CSTK) IA_CSTK ltac:(lia) ltac:(lia) ltac:(lia)) as (A1 & A2).
          exact (djf_sh (ca_L v) _ _ FKB F8 A1 A2 ltac:(lia)).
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
          { rewrite nshz_eqI by lia. rewrite ECS. Z.to_euclidean_division_equations; lia. }
          rewrite E. replace (AsanEmbed.shad (fa_ofA (ca_sp v) - IA_CSTK) + 2048
                              - AsanEmbed.shad (fa_ofA (ca_sp v) - IA_CSTK)) with 2048 by lia.
          apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.FrameShAClient.aclient_range_shadow; [lia | lia | change (2 ^ 47) with 140737488355328; lia].
        * (* the state *)
          right. left. destruct BS as (b & Hb & B1 & B2). exists (to_ablock b). split.
          -- right. apply in_or_app. left. apply in_map. exact Hb.
          -- destruct b as [[p A] k]. unfold to_ablock, ab3_addr, ab3_size in *.
             cbn [fst snd ABase.ab_addr ABase.ab_size] in *. lia.
        * (* the z_stream *)
          right. left. destruct BZ as (b & Hb & B1 & B2). exists (to_ablock b). split.
          -- right. apply in_or_app. left. apply in_map. exact Hb.
          -- destruct b as [[p A] k]. unfold to_ablock, ab3_addr, ab3_size in *.
             cbn [fst snd ABase.ab_addr ABase.ab_size] in *. lia.
        * (* the output, when not empty *)
          right. left. destruct (BO ltac:(lia)) as (b & Hb & B1 & B2). exists (to_ablock b). split.
          -- right. apply in_or_app. left. apply in_map. exact Hb.
          -- destruct b as [[p A] k]. unfold to_ablock, ab3_addr, ab3_size in *.
             cbn [fst snd ABase.ab_addr ABase.ab_size] in *. lia.
      + (* the scratch ranges lie in the fake region and its shadow *)
        rewrite ESCR. intros x Hx. unfold A_infwEntry.fk_scrA in Hx. unfold fake_out. cbn [in_franges] in *. lia.
    - (* itb_mem *)
      exists st. constructor; [rewrite ELB; exact HP | exact T1 | exact T2 | exact T3 | exact T4 | exact SW].
  Qed.

  (**          's frame laws for HP_enI / HP_mfSI / HP_mfSHI *)
  Hypothesis FSH : FrameShA.frame_sh_a AI.
  Hypothesis FBLK : FrameShA.frame_blk_a AI.

  (** HPI at the stack_malloc return memory m', from the memory m before the entry (the tables' shadows there) *)
  Lemma HPI_entryA : forall (v : icvA) (RNG : footprint) (st : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.astate)
      (LB LBL : list ablk3) (FK : list ABase.ablock) (m m' : word -> option byte) (lo : Z),
    ca_LB v = FKBo0 (ca_NF v) :: map to_ablock (LB ++ LBL) ++ FK ->
    ca_SCR v = A_infwEntry.fk_scrA (ca_L v) (ca_NF v) ->
    ca_CSP v = fa_ofA (ca_sp v) ->
    ictxA v ->
    AHEAPa (ca_L v) RNG st (ca_LB v) m' ->
    A_infwEntry.infw_fkokA (ca_L v) (ca_NF v) ->
    ABase.ablk (ABase.al_fake (ca_L v)) (ABase.al_fake (ca_L v) + AFake_iface.FAKESZ) ->
    ABase.al_fake (ca_L v) mod 8 = 0 ->
    AFake_iface.afake_rng (ca_L v) RNG ->
    getr (ca_R0 v) 4 = zw RATP_A ->
    ATOP + 4096 <= lo -> HIGHMEM_LO <= lo -> lo + A_infwStmt.INFW_STACK_A <= ca_sp v ->
    ca_sp v <= ABase.al_top (ca_L v) ->
    A_infwStmt.in_blocksA (LB ++ LBL) (ca_S v) 7176 -> A_infwStmt.in_blocksA (LB ++ LBL) (ca_ZP v) 112 ->
    (0 < ca_NI v -> A_infwStmt.in_blocksA (LB ++ LBL) (ca_I0 v) (ca_NI v)) ->
    (0 < ca_NO v -> A_infwStmt.in_blocksA (LB ++ LBL) (ca_P0 v) (ca_NO v)) ->
    (0 < ca_WN v -> A_infwStmt.in_blocksA (LB ++ LBL) (ca_WB v) (ca_WN v) \/ (ca_WB v = 0 /\ ca_WN v <= 32768)) ->
    shz s6a_segs m AddrAU.d_inflate_table__lbase 62 -> shz s6a_segs m AddrAU.d_inflate_table__lext 62 ->
    shz0 s6a_segs m AddrAU.d_inflate_table__dbase 64 -> shz0 s6a_segs m AddrAU.d_inflate_table__dext 64 ->
    agree_out ([(ca_sp v - 672, 672)] ++ fake_out (ca_L v) ++ stk_out (fa_ofA (ca_sp v)) SM_STK) m m' ->
    StackA.stk_shz0 s6a_segs m' (ca_CSP v) IA_CSTK ->
    A_infwHPA.HPI AI v RNG m'.
  Proof using FHB FFA.
    intros v RNG st LB LBL FK m m' lo ELB ESCR ECSP C HP FOK FKB F8 FPK R4 LO1 LO2 LO3 SPT BS BZ BI BO BW T1 T2 T3 T4 AG
      SZ.
    pose proof (InflMem6a.fa_ofA_bounds (ca_sp v)) as ((Fa1 & Fa2) & Fa3).
    unfold A_infwStmt.INFW_STACK_A, IA_SAVE in *.
    pose proof (AMalloc_iface.AI_layout AI (ca_L v) RNG st _ m' HP) as (_ & _ & ATP & _).
    change (2 ^ 47) with 140737488355328 in ATP.
    assert (HS : ATOP + 4096 <= ca_sp v - 672 - 31 - 4096) by lia.
    apply (HPI_ofA v RNG st LB LBL FK m' lo ELB ESCR ECSP C HP FOK FKB F8 FPK R4 LO1 LO2
             ltac:(unfold A_infwStmt.INFW_STACK_A; lia) SPT BS BZ BI BO BW).
    - exact (shz_agree s6a_segs _ m m' AddrAU.d_inflate_table__lbase 62 ltac:(lia) ltac:(lia) AG
               (tab_entry_apartA (ca_L v) (ca_sp v) AddrAU.d_inflate_table__lbase 62 FKB HS ltac:(lia) ltac:(lia) ltac:(lia)) T1).
    - exact (shz_agree s6a_segs _ m m' AddrAU.d_inflate_table__lext 62 ltac:(lia) ltac:(lia) AG
               (tab_entry_apartA (ca_L v) (ca_sp v) AddrAU.d_inflate_table__lext 62 FKB HS ltac:(lia) ltac:(lia) ltac:(lia)) T2).
    - exact (shz0_agree s6a_segs _ m m' AddrAU.d_inflate_table__dbase 64 AG
               (tab_entry_apartA (ca_L v) (ca_sp v) AddrAU.d_inflate_table__dbase 64 FKB HS ltac:(lia) ltac:(lia) ltac:(lia)) T3).
    - exact (shz0_agree s6a_segs _ m m' AddrAU.d_inflate_table__dext 64 AG
               (tab_entry_apartA (ca_L v) (ca_sp v) AddrAU.d_inflate_table__dext 64 FKB HS ltac:(lia) ltac:(lia) ltac:(lia)) T4).
    - rewrite ECSP in SZ |- *. apply stk_shw_ofA; [exact SZ | | |]; unfold IA_CSTK, HIGHMEM_LO in *;
        Z.to_euclidean_division_equations; lia.
  Qed.

  (** the hbuf frame NF: its first 24 bytes in its block, its shadow in the fake region's shadow (HP_enI's premises) *)
  Lemma nf_okA : forall (v : icvA) (LB LBL : list ablk3) (FK : list ABase.ablock),
    ca_LB v = FKBo0 (ca_NF v) :: map to_ablock (LB ++ LBL) ++ FK ->
    A_infwEntry.infw_fkokA (ca_L v) (ca_NF v) -> ABase.al_fake (ca_L v) mod 8 = 0 ->
    A_infwHPA.inblkI (ca_LB v) (ca_NF v) 24
    /\ shadow_of (ABase.al_fake (ca_L v)) <= shadow_of (ca_NF v)
    /\ shadow_of (ca_NF v) + 8 <= shadow_of (ABase.al_fake (ca_L v)) + AFake_iface.FAKESZ / 8.
  Proof using .   (*           R-pin (            (b)): the list its proof uses *)
    intros v LB LBL FK ELB (FO1 & FO2 & FO3 & FO4 & FO5) F8. split; [|split].
    - rewrite ELB. exists (FKBo0 (ca_NF v)). split; [left; reflexivity|]. cbn [ABase.ab_addr ABase.ab_size].
      unfold AFake_iface.fk_fsize. change (2 ^ (6 + 0)) with 64. lia.
    - rewrite !ShadowSym.shadow_of_div. change (2 ^ 3) with 8. Z.to_euclidean_division_equations; lia.
    - rewrite !ShadowSym.shadow_of_div. change (2 ^ 3) with 8. unfold AFake_iface.FAKESZ in *.
      Z.to_euclidean_division_equations; lia.
  Qed.

  (** InflA_CallF.hpkA (the plain loop's read-through premise) at the body's context, from HPI at m' *)
  Theorem HPK_ofA : forall (v : icvA) (RNG : footprint) (LB LBL : list ablk3) (FK : list ABase.ablock)
      (m' : word -> option byte) (put0 : Z),
    ca_LB v = FKBo0 (ca_NF v) :: map to_ablock (LB ++ LBL) ++ FK ->
    A_infwEntry.infw_fkokA (ca_L v) (ca_NF v) -> ABase.al_fake (ca_L v) mod 8 = 0 ->
    ictxA v -> A_infwHPA.HPI AI v RNG m' -> 0 <= put0 ->
    InflA_CallF.hpkA v (A_infwHPA.HPI AI) RNG m' put0.
  Proof using FSH FBLK.
    intros v RNG LB LBL FK m' put0 ELB FOK F8 C HM H0 M1 M2 p Hp AG1 GR1 MF.
    destruct (nf_okA v LB LBL FK ELB FOK F8) as (NB & S1 & S2).
    pose proof (A_infwHPA.HP_enI AI FSH FBLK v RNG m' M1 C HM NB S1 S2 AG1 GR1) as HM1.
    exact (A_infwHPA.HP_mfSI AI FSH FBLK v RNG put0 p M1 M2 C HM1 MF H0 Hp).
  Qed.

  (** InflA_CallAh.hpkAH (the header loop's) likewise, the record's ranges in live blocks *)
  Theorem HPKH_ofA : forall (v : icvA) (RNG : footprint) (LB LBL : list ablk3) (FK : list ABase.ablock)
      (hb : InflHdSA.hbufsA) (g : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.GzHeader.gz_header)
      (m' : word -> option byte) (put0 : Z),
    ca_LB v = FKBo0 (ca_NF v) :: map to_ablock (LB ++ LBL) ++ FK ->
    A_infwEntry.infw_fkokA (ca_L v) (ca_NF v) -> ABase.al_fake (ca_L v) mod 8 = 0 ->
    Forall (fun iv => A_infwHPA.inblkI (ca_LB v) (fst iv) (snd iv - fst iv)) (A_infwHPA.hfp_ivlsA (ca_hd v) hb g) ->
    ictxA v -> A_infwHPA.HPI AI v RNG m' -> 0 <= put0 ->
    InflA_CallAh.hpkAH v (A_infwHPA.HPI AI) hb RNG m' g put0.
  Proof using FSH FBLK.
    intros v RNG LB LBL FK hb g m' put0 ELB FOK F8 HB C HM H0 M1 M2 p Hp AG1 GR1 MF.
    destruct (nf_okA v LB LBL FK ELB FOK F8) as (NB & S1 & S2).
    pose proof (A_infwHPA.HP_enI AI FSH FBLK v RNG m' M1 C HM NB S1 S2 AG1 GR1) as HM1.
    exact (A_infwHPA.HP_mfSHI AI FSH FBLK v RNG hb g put0 p M1 M2 C HB HM1 MF H0 Hp).
  Qed.
End HPtop.
End FXG.
