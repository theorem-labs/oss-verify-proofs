(*                      (                          helper;                      ;            row): AU twin by the 11-15 Both
   route (port_r4 +            , retarget_r5 +            ;                          ,                   ), then                 
   (REVIEW decisions / fixed-table aliases / AddrAUo struct names / comment addresses): {}. Dis compare AU r2 vs 17b Both:
   EQUAL up to addresses (                   ,          ; data objects EQUAL). *)
(*            (shared C5               , rules                ):                               ,                 11-15 text                            (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* b2 (                ), seat of             ,             the both image's edition of                  (ASan text md5                                 ): its Require lines and qualified names point at Both/, and the numbers of its rules are re-ported (            has every changed line,              every number in the image's range). Comments below are the ASan text's and may name ASan numbers. *)
(*                    driver-world (dsl-ASan,                   tree) edition of my        InflA_En6a.v (md5                                 ): LN. paths to the top level, AddrA values by name *)
(* inflate() on ASan, G0 (g-residue,           ): the entry's change set and CMEMA across it:
   - en_F: the four ranges the entry writes outside the state block (the frame [FA, sp), hbuf's frame header
     [NF, NF + 24), hbuf's shadow, the callees' stack, which holds the real-stack      ). r2: the header only, not the
     whole frame, so the flag-pointer word at NF + 56 that the return block reads survives the entry;
   - cma_rd_s_all / disj_S_all: every range CMEMA reads, and the state block, are apart from en_F;
   - cmA_step: a change inside en_F keeps CMEMA (mem_inv and the callees' stack shadow carried here). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState InflateArms Inflate.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S Require Import ISLayout.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require StackA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowE1.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require RtCellsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Callee6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Mem Arr.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbRt6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflMem6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflMemS6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_En5a.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

(* a range that misses another one pointwise lies below or above it *)
Lemma apart_of_forall : forall a n b c, 0 < n -> b < c -> (forall x, a <= x < a + n -> ~ (b <= x < c)) ->
  a + n <= b \/ c <= a.
Proof.
  intros a n b c Hn Hbc H.
  destruct (Z_le_gt_dec (a + n) b) as [L|L]; [left; exact L|].
  destruct (Z_le_gt_dec c a) as [L'|L']; [right; exact L'|].
  exfalso. apply (H (Z.max a b)); lia.
Qed.

(* the shadow of a range apart from a 64-byte 8-aligned frame misses the frame's 8 shadow bytes *)
Lemma sh_sh_apart : forall N P len x, 0 <= N -> N mod 8 = 0 -> 0 <= P -> 0 < len -> (P + len <= N \/ N + 64 <= P) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of P <= x < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of P + Z.of_nat (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.nshz P len) -> ~ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of N <= x < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of N + 8).
Proof.
  intros N P len x HN HN8 HP Hl HD Hx Hy. unfold shadow_of, nshz in *.
  rewrite !Z.shiftr_div_pow2 in * by lia.
  rewrite Z2Nat.id in Hx by (Z.div_mod_to_equations; lia).
  Z.div_mod_to_equations. lia.
Qed.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.
Section Ent.
  Variable v : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.icvA.
  Local Abbreviation sp := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_sp v). Local Abbreviation ZP := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_ZP v).
  Local Abbreviation S := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_S v). Local Abbreviation I0 := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_I0 v). Local Abbreviation P0 := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_P0 v).
  Local Abbreviation WB := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_WB v). Local Abbreviation NI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_NI v). Local Abbreviation NO := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_NO v).
  Local Abbreviation WN := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_WN v). Local Abbreviation NF := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_NF v). Local Abbreviation CSP := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_CSP v).
  Local Abbreviation FA := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.fa_ofA (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_sp v)).
  Local Abbreviation CS := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_CSP v - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.IA_CSTK).

  (** what the entry writes outside the state block *)
  Definition en_F : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.franges := [(FA, sp - FA); (NF, 24); (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of NF, 8); (CS, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.IA_CSTK)].

  Local Ltac base C :=
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ia_sp v C) as (Csp1 & Csp2 & Csp3 & Csp4); pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ia_NF v C) as (CN1 & CN2 & CN3);
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ia_CSP v C) as (CC1 & CC2 & CC3); pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ia_ZP v C) as (CZ1 & CZ2 & CZ3);
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ia_S v C) as (CS1 & CS2 & CS3); pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ia_I0 v C) as (CI1 & CI2 & CI3);
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ia_P0 v C) as (CP1 & CP2 & CP3); pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ia_WB v C) as (CW1 & CW2 & CW3);
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ia_CShi v C) as CHi; pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflMemS6a.ia_nfr8 v C) as N8;
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ia_am v C) as (Am_C & Am_F & Am_N & Am_Z & Am_S & Am_I & Am_P & Am_W & Am_lf & Am_df & Am_or & _);
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflMem6a.fa_ofA_bounds sp) as (Fa1 & Fa2); unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.IA_SAVE, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.IA_CSTK, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.IA_NFR, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.HIGHMEM_LO in *.

  Local Ltac fl := unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.IA_NFR, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.IA_CSTK, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.IA_SAVE in *; lia.

  (* an object apart from hbuf's frame, from the pointwise fact ictxA states *)
  Local Ltac nf_apart Hd x0 :=
    apply apart_of_forall; [lia | lia | intros x0 ?; exact (proj2 (proj2 (Hd x0 ltac:(lia))))].

  (** every range CMEMA reads is apart from what the entry writes *)
  Lemma cma_rd_s_all : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ictxA v -> forall a n, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_En5a.cma_rd_s v a n -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.disj_franges en_F a n.
  Proof.
    intros C a n H x Hx Hin. base C. unfold en_F in Hin. cbn [in_franges] in Hin. unfold IA_NFR, IA_CSTK in Hin.
    unfold cma_rd_s in H. destruct H as [H|[H|[H|[H|[H|H]]]]].
    - assert (SHo : 2147450880 <= shadow_of NF).
      { unfold shadow_of, SHB. pose proof (Z.shiftr_nonneg NF 3) as K. lia. }
      lia.
    - destruct (ia_d_sZ v C x ltac:(lia)) as (N1 & N2 & N3).
      pose proof (no_shadow_inS ZP 112 NF 64 x Am_Z Am_N ltac:(lia) ltac:(lia)) as N4. rewrite N8 in N4. fl.
    - destruct (ia_d_sI v C x ltac:(lia)) as (N1 & N2 & N3).
      pose proof (no_shadow_inS I0 NI NF 64 x Am_I Am_N ltac:(lia) ltac:(lia)) as N4. rewrite N8 in N4. fl.
    - destruct (ia_d_sP v C x ltac:(lia)) as (N1 & N2 & N3).
      pose proof (no_shadow_inS P0 NO NF 64 x (Am_P ltac:(lia)) Am_N ltac:(lia) ltac:(lia)) as N4. rewrite N8 in N4.
      fl.
    - destruct (ia_d_sW v C x ltac:(lia)) as (N1 & N2 & N3).
      pose proof (no_shadow_inS WB WN NF 64 x (Am_W ltac:(lia)) Am_N ltac:(lia) ltac:(lia)) as N4. rewrite N8 in N4.
      fl.
    - destruct H as (P & len & HinP & HL & -> & ->).
      pose proof (ia_shz_am v C P len HinP HL) as AmP.
      assert (DPN : P + len <= NF \/ NF + 64 <= P).
      { unfold ia_shz_rngs in HinP. cbn [In] in HinP.
        destruct HinP as [E|[E|[E|[E|[E|[E|[E|[E|[]]]]]]]]]; injection E as <- <-.
        - nf_apart (ia_d_sZ v C) x0.
        - nf_apart (ia_d_sS v C) x0.
        - nf_apart (ia_d_sI v C) x0.
        - nf_apart (ia_d_sP v C) x0.
        - nf_apart (ia_d_sW v C) x0.
        - left. unfold IA_LENFIX. lia.
        - left. unfold IA_DISTFIX. lia.
        - left. unfold IA_ORDER. lia. }
      destruct Hin as [Hin|[Hin|[Hin|[Hin|[]]]]].
      + exact (no_shadow_inS FA (sp - FA) P len x Am_F AmP HL ltac:(lia) Hx).
      + exact (no_shadow_inS NF 64 P len x Am_N AmP HL ltac:(lia) Hx).
      + exact (sh_sh_apart NF P len x ltac:(lia) ltac:(Z.div_mod_to_equations; lia) ltac:(unfold amem_rng, SHB, HIGHMEM_LO in AmP; lia) HL DPN Hx Hin).
      + exact (no_shadow_inS (CSP - 16384) 16384 P len x Am_C AmP HL ltac:(lia) Hx).
  Qed.

  (** the state block is apart from what the entry writes *)
  Lemma disj_S_all : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ictxA v -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.disj_franges en_F S 7176.
  Proof.
    intros C x Hx Hin. base C. unfold en_F in Hin. cbn [in_franges] in Hin. unfold IA_NFR, IA_CSTK in Hin.
    destruct (ia_d_sS v C x Hx) as (N1 & N2 & N3).
    pose proof (no_shadow_inS S 7176 NF 64 x Am_S Am_N ltac:(lia) Hx) as N4. rewrite N8 in N4. fl.
  Qed.

  (** a change inside en_F keeps CMEMA *)
  Lemma cmA_step : forall (s : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.inflate_state) (c : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.icall) (M M' : word -> option byte) (F : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.franges),
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ictxA v -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_En5a.CMEMA v s c M -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.agree_out F M M' -> (forall x, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.in_franges F x -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.in_franges en_F x) ->
    (forall x : word, M x <> None -> M' x <> None) ->
    (forall x : word, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of NF <= bv_unsigned x < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of NF + 8 -> M x <> None) ->
    0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ic_next_out c <= NO -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_En5a.CMEMA v s c M'.
  Proof.
    intros s c M M' F C HM HA HF HG WSH Hput.
    assert (HA' : agree_out en_F M M') by (exact (agree_out_weaken F en_F M M' HA HF)).
    apply (cmemA_agree v s c M M' en_F C HM HA' HG); [| exact (cma_rd_s_all C) | exact (disj_S_all C) | | exact Hput].
    - apply (mem_inv_agree en_F M M' HA'); [| exact (cm_inv _ _ _ _ HM)].
      intros x Hx. unfold en_F in Hx. cbn [in_franges] in Hx.
      destruct Hx as [Hx|[Hx|[Hx|[Hx|[]]]]].
      + exact (cm_map_f _ _ _ _ HM x ltac:(lia)).
      + exact (cm_map_N _ _ _ _ HM x ltac:(unfold IA_NFR; lia)).
      + exact (WSH x Hx).
      + exact (cm_map_cs _ _ _ _ HM x Hx).
    - pose proof (cm_sh _ _ _ _ HM) as (_ & _ & _ & _ & _ & _ & _ & _ & Stk).
      eapply stk_shz0_agree; [exact HA' | | exact Stk].
      base C. pose proof (ia_sh_CN v C) as SCN. unfold IA_CSTK in SCN.
      intros y Hy Hin. unfold en_F in Hin. cbn [in_franges] in Hin. unfold IA_NFR, IA_CSTK in Hin, Hy.
      pose proof (no_shadow_inS FA (sp - FA) (CSP - 16384) 16384 y Am_F Am_C ltac:(lia)) as K1.
      pose proof (no_shadow_inS NF 64 (CSP - 16384) 16384 y Am_N Am_C ltac:(lia)) as K2.
      pose proof (no_shadow_inS (CSP - 16384) 16384 (CSP - 16384) 16384 y Am_C Am_C ltac:(lia)) as K3.
      destruct Hin as [Hin|[Hin|[Hin|[Hin|[]]]]].
      + exact (K1 ltac:(lia) Hy).
      + exact (K2 ltac:(lia) Hy).
      + lia.
      + exact (K3 ltac:(lia) Hy).
  Qed.
End Ent.
End FXG.
