(*            (shared C5               , rules                ):                               ,                 11-15 text                            (unreplayed copy, md5                                 ):
   module paths and short qualifiers only. Image values: see the RETARGET notes below (none yet = the 11-15
   values). *)
(*                    (ASan deflate kit): the ASan half of the deflate walks' kit, beside the converted DeflKit6a.
   AF6a is what the ASan code needs on the current memory, besides U's DI: the runtime cells (RtCellsA.rt_cellsA: the
   shadow base, the use-after-return flag, the cells __asan_memcpy / __asan_memset read), the zero shadow of the
   state, the window, prev, head, the pending buffer and the z_stream, the shadow of the output and input buffers (a
   partial last granule allowed), the zero shadow of the free stack window below the walked function's entry sp and
   of the crc tables, and (r2, for Callee6a r3) a 64-aligned window with writable shadow around each region whose
   slices are handed to __asan_memcpy / __asan_memset (rwin). DKHA adds AF6a at the start, the alignment and the
   HighMem placement of the stack window, to DeflKit6a.DKH.
   Every region DI lets a walk write (DeflKit6a.GDo) lies in LowMem or HighMem (ZRH6a.zrh_band, DUA/LayoutA), and
   every shadow byte of an address below 2^47 lies between them, so AF6a survives every such change (AF_agree). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require DAUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import
  SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux DSLayout ZSLayout FillWinMem TreeMem BitsModel BitsModel2
  RomRead TreesRod FlushBlockModel BitsLib DeflM.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import
  ZIface ZChkAdl DeflateState Trees TreeModel SendModel DeflateLz DeflateBlk LmatchModel FillWinModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S Require Import DS6 DeflSlow6_1_free DeflSlow6_4_free.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Mem Arr Step Cells.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowWrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require ShadowKitA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DS6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DKBase6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TreesRod6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TreesApi6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TrApi6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DeflBlkApi6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DeflKit6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowE1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowSym. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import RtCellsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Callee6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AUB21 Require Import Ck6aStmt.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

(** r2: a region R of n bytes that __asan_memcpy / __asan_memset may be handed slices of: in LowMem or HighMem with 8
    bytes of slack, inside a 64-aligned window whose shadow is writable (Callee6a r3's asan_win, for every slice) *)
Definition rwin (m : word -> option byte) (R n : Z) : Prop :=
  amem_rng R (n + 8) /\
  exists RLO RHI, RLO mod 64 = 0 /\ RHI mod 64 = 0 /\ 0 <= RLO <= R /\ R + n <= RHI <= 2 ^ 47 /\ RLO < RHI
                  /\ shw s6a_segs m RLO (RHI - RLO).

Definition AF6a (S : Z) (p : ds_ptrs) (zp : zs_ptrs) (ds : deflate_state) (sp K FR : Z) (m : word -> option byte) : Prop :=
  rt_cellsA m
  /\ shz0 s6a_segs m S ds6_SIZE
  /\ shz0 s6a_segs m (p_window p) (2 * ds_w_size ds) /\ shz0 s6a_segs m (p_prev p) (2 * ds_w_size ds)
  /\ shz0 s6a_segs m (p_head p) (2 * ds_hash_size ds) /\ shz0 s6a_segs m (p_pending_buf p) (ds_lit_bufsize ds * 4)
  /\ shz0 s6a_segs m (p_strm p) zsl_SIZE
  /\ (forall P' len', zp_out zp <= P' -> P' + len' <= zp_out zp + (Z.of_nat (length (cs_out_rev (ds_strm ds))) + cs_avail_out (ds_strm ds)) ->
      0 < len' -> shz s6a_segs m P' len')
  /\ stk_shz0 s6a_segs m (sp - FR) (K - FR)
  /\ ck_tabs_shz0 m
  /\ (forall P' len', zp_in zp <= P' -> P' + len' <= zp_in zp + arr_len (cs_input (ds_strm ds)) -> 0 < len' ->
      shz s6a_segs m P' len')
  /\ rwin m (p_window p) (2 * ds_w_size ds) /\ rwin m (p_pending_buf p) (ds_lit_bufsize ds * 4)
  /\ rwin m (zp_out zp) (Z.of_nat (length (cs_out_rev (ds_strm ds))) + cs_avail_out (ds_strm ds))
  (* (B) NULL next_in (unit-d,         YES       ): only a non-empty input has a window *)
  /\ (0 < arr_len (cs_input (ds_strm ds)) -> rwin m (zp_in zp) (arr_len (cs_input (ds_strm ds)))).

(** a slice of an rwin region meets asan_win *)
Lemma asan_win_rwin : forall m R n P len,
  rwin m R n -> R <= P -> P + len <= R + n -> 0 <= len -> len <= 2 ^ 40 -> asan_win m P len.
Proof.
  intros m R n P len (Ha & RLO & RHI & H1 & H2 & H3 & H4 & H4' & H5) HP1 HP2 Hl0 Hl1.
  split; [unfold amem_rng in *; lia|]. split; [exact Hl1|].
  exists RLO, RHI. split; [exact H1|]. split; [exact H2|]. split; [lia|]. split; [lia | exact H5].
Qed.

(** rwin across a change outside the shadow gap *)
Lemma rwin_agree : forall (Fc : franges) m m' R n,
  rwin m R n -> agree_out Fc m m' -> (forall x, in_franges Fc x -> x < SHB \/ HIGHMEM_LO <= x) ->
  rwin m' R n.
Proof.
  intros Fc m m' R n (Ha & RLO & RHI & H1 & H2 & H3 & H4 & H4' & H5) Hag NG.
  split; [exact Ha|]. exists RLO, RHI. split; [exact H1|]. split; [exact H2|]. split; [exact H3|]. split; [exact H4|].
  split; [exact H4'|].
  unfold shw in *. eapply ShadowKitA.wr_at_agree; [exact H5 | exact Hag |].
  intros i Hi Hin. pose proof (NG _ Hin) as G.
  pose proof (shadow_in_gap RLO ltac:(lia)) as G0. pose proof (shadow_in_gap (RHI - 1) ltac:(lia)) as G1.
  assert (NE : Z.of_nat (nshz RLO (RHI - RLO)) = Z.shiftr (RHI - 1) 3 - Z.shiftr RLO 3 + 1).
  { unfold nshz. replace (RLO + (RHI - RLO) - 1) with (RHI - 1) by lia. rewrite Z2Nat.id; [reflexivity|]. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
    Z.div_mod_to_equations. lia. }
  rewrite NE in Hi. unfold shadow_of in *. unfold SHB, HIGHMEM_LO in *. lia.
Qed.

Record DKHA (ROM : (word -> option byte) -> Prop) (mem : word -> option byte) (S : Z) (p : ds_ptrs) (zp : zs_ptrs)
           (ds : deflate_state) (flush : Z) (ra : word) (sp K FR : Z) : Prop := {
  dka_h : DKH ROM mem S p zp ds flush ra sp K FR;
  dka_af : AF6a S p zp ds sp K FR mem;
  dka_al : sp mod 16 = 0 /\ K mod 16 = 0 /\ FR mod 16 = 0;
  dka_fr : FR < K;
  dka_hi : HIGHMEM_LO <= sp - K /\ sp <= 2 ^ 47 }.

(** generic: shadow ranges below 2^47 are apart from LowMem / HighMem addresses *)
Lemma nogap_apart_shadow : forall (Fc : franges) P len,
  (forall x, in_franges Fc x -> x < SHB \/ HIGHMEM_LO <= x) -> 0 <= P -> 0 < len -> P + len <= 2 ^ 47 ->
  disj_franges Fc (shadow_of P) (Z.of_nat (nshz P len)).
Proof.
  intros Fc P len HF HP Hl HT y Hy Hin. specialize (HF y Hin).
  pose proof (shadow_in_gap P ltac:(lia)) as G0. pose proof (shadow_in_gap (P + len - 1) ltac:(lia)) as G1.
  assert (NE : Z.of_nat (nshz P len) = Z.shiftr (P + len - 1) 3 - Z.shiftr P 3 + 1).
  { unfold nshz. rewrite Z2Nat.id; [reflexivity|]. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
    Z.div_mod_to_equations. lia. }
  unfold shadow_of in G0, G1, Hy. rewrite NE in Hy. lia.
Qed.

(* rw_cells read only the bytes they cover *)
Lemma rw_cells_eq_on : forall (m m' : word -> option byte) A cs,
  Step.rw_cells s6a_segs m A cs ->
  (forall x : word, A <= bv_unsigned x < A + Z.of_nat (Cells.cells_size cs) -> m' x = m x) ->
  Step.rw_cells s6a_segs m' A cs.
Proof.
  intros m m' A cs [[Hwf (Ha & Hl & Hb)] (Ha' & Hl' & Hw)] E.
  rewrite Cells.cells_bytes_length in Hl, Hb by exact Hwf.
  split; [split; [exact Hwf|] | ].
  - split; [lia|]. split; [rewrite Cells.cells_bytes_length by exact Hwf; lia|].
    intros i Hi. rewrite Cells.cells_bytes_length in Hi by exact Hwf. rewrite <- (Hb i Hi).
    unfold Mem.mrd. rewrite E; [reflexivity|]. rewrite Mem.wa_unsigned by lia. lia.
  - split; [lia|]. split; [lia|]. intros i Hi. unfold wview. rewrite E.
    + exact (Hw i Hi).
    + rewrite Mem.wa_unsigned by lia. lia.
Qed.

(** the runtime cells (D6A/RtCellsA) are all inside the image *)
Lemma rt_cellsA_agree : forall (Fc : franges) (m m' : word -> option byte),
  rt_cellsA m -> agree_out Fc m m' -> (forall x, in_franges Fc x -> ~ (IMG6A_LO <= x < IMG6A_HI)) -> rt_cellsA m'.
Proof.
  intros Fc m m' (SB & UA & UG & RT & LY) Hag NIx.
  assert (NI : forall x : word, IMG6A_LO <= bv_unsigned x < IMG6A_HI -> m' x = m x).
  { intros x Hx. apply Hag. intro Hin. exact (NIx _ Hin Hx). }
  unfold rt_cellsA. split; [|split; [|split; [|split]]].
  - destruct SB as [G V]. split; eapply rw_cells_eq_on; [exact G | | exact V | ];
      intros x Hx; apply NI; cbn [Cells.cells_size Cells.csize] in Hx; unfold A_SHGOT, A_SHVAR, IMG6A_LO, IMG6A_HI in *; lia.
  - unfold uar_on in *. eapply rw_cells_eq_on; [exact UA|].
    intros x Hx; apply NI; cbn [Cells.cells_size Cells.csize] in Hx; unfold A_UAR, IMG6A_LO, IMG6A_HI in *; lia.
  - eapply rw_cells_eq_on; [exact UG|].
    intros x Hx; apply NI; cbn [Cells.cells_size Cells.csize] in Hx; unfold A_UARGOT, IMG6A_LO, IMG6A_HI in *; lia.
  - destruct RT as (R1 & R2 & R3 & R4). unfold RtCellsA.rt_asan_mem.
    repeat split; (eapply cell_agree_out; [exact Hag | | | | eassumption]);
      try (intros x Hx Hin; pose proof (NIx x Hin) as NO; unfold IMG6A_LO, IMG6A_HI in NO; lia); cbn; lia.
  - destruct LY as [L1 L2]. split; eapply rw_cells_eq_on; [exact L1 | | exact L2 | ];
      intros x Hx; apply NI; cbn [Cells.cells_size Cells.csize] in Hx; unfold IMG6A_LO, IMG6A_HI in *; lia.
Qed.

(** the deflate state's arrays read only bytes inside the state *)
Lemma dsl_arrays_agree6a : forall F (m m' : word -> option byte) S ds,
  dsl_arrays s6a_segs m S ds -> agree_out F m m' -> disj_franges F S 5968 -> 0 <= S -> S + 5968 <= 2 ^ 64 ->
  dsl_arrays s6a_segs m' S ds.
Proof.
  intros F m m' S ds (B1 & B2 & B3 & B4 & B5 & B6 & B7 & B8 & B9) Hag Hd H0 H1.
  repeat split; (eapply cells_agree_out; [exact Hag | | | | | eassumption]; [intros x Hx; apply Hd; lia | lia | lia | lia]).
Qed.

(* BR across a change apart from the state and the pending buffer, inside BR's frame list *)
Lemma BR_agree_far : forall F mem0 S p PBL (m m' : word -> option byte) s (Fc : franges),
  BRH F S p PBL -> BR6a F mem0 S p PBL m s -> agree_out Fc m m' -> (forall x, in_franges Fc x -> in_franges F x) ->
  disj_franges Fc S dsl_SIZE -> disj_franges Fc (p_pending_buf p) PBL ->
  (forall x, m x <> None -> m' x <> None) ->
  BR6a F mem0 S p PBL m' s.
Proof.
  intros F mem0 S p PBL m m' s Fc HL (A & B & C & D & E & G & H & I & J) Hag HFc DS DP HGR.
  destruct HL as (HS & HPB & Hdisj & _). unfold BR. unfold dsl_SIZE in *.
  pose proof (proj1 HS) as HS0. pose proof (proj2 HS) as HS1.
  split; [eapply dsl_scalars_agree; [exact A | exact Hag | exact DS | exact HS0 | unfold dsl_SIZE; lia]|].
  split; [eapply dsl_arrays_agree6a; [exact B | exact Hag | exact DS | lia | lia]|].
  split; [exact C|].
  split.
  { destruct (Z_le_gt_dec PBL 0) as [Hz|Hz]; [intros i Hi; lia|].
    eapply cells_agree_out; [exact Hag | intros x Hx; apply DP; lia | lia | lia | lia | exact D]. }
  split; [exact E|].
  split; [eapply agree_out_trans; [exact G | eapply agree_out_weaken; [exact Hag | exact HFc]]|].
  split; [intros x Hx; apply HGR; apply H; exact Hx|]. split; [intros x Hx; apply HGR; apply I; exact Hx|].
  intros x Hx. apply HGR, J, Hx.
Qed.

(** the zero shadow of a sub-range *)
Lemma shz0_sub : forall (m : word -> option byte) P len P' len',
  shz0 s6a_segs m P len -> 0 <= P -> P <= P' -> P' + len' <= P + len -> 0 < len' ->
  shz0 s6a_segs m P' len'.
Proof.
  intros m P len P' len' H HP H1 H2 Hl. unfold shz0, Arr.u8ro in *. destruct H as (H0 & Hb & H).
  rewrite repeat_length in Hb, H.
  assert (NE : forall a l, 0 <= a -> 0 < l -> Z.of_nat (nshz a l) = (a + l - 1) / 8 - a / 8 + 1).
  { intros a l Ha Hl'. unfold nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
    rewrite Z2Nat.id by (Z.div_mod_to_equations; lia). reflexivity. }
  pose proof (NE P' len' ltac:(lia) Hl) as N'. pose proof (NE P len ltac:(lia) ltac:(lia)) as N.
  unfold shadow_of in *. rewrite !Z.shiftr_div_pow2 in * by lia. change (2 ^ 3) with 8 in *.
  split; [Z.div_mod_to_equations; lia|]. split; [rewrite repeat_length; Z.div_mod_to_equations; lia|].
  intros i Hi. rewrite repeat_length in Hi. rewrite nth_error_repeat by exact Hi.
  set (j := P' / 8 + Z.of_nat i - P / 8).
  assert (Hj0 : 0 <= j) by (subst j; Z.div_mod_to_equations; lia).
  assert (HjN : (Z.to_nat j < nshz P len)%nat) by (subst j; Z.div_mod_to_equations; lia).
  specialize (H (Z.to_nat j) HjN). rewrite nth_error_repeat in H by exact HjN.
  replace (P / 8 + SHB + Z.of_nat (Z.to_nat j)) with (P' / 8 + SHB + Z.of_nat i) in H by (subst j; lia).
  exact H.
Qed.

(* a callee whose effect may reach its stack window's shadow, but gives that shadow back zero, changes only the window *)
Lemma stk_out_tighten : forall (m m' : word -> option byte) spc STK,
  agree_out (stk_out spc STK) m m' -> stk_shz0 s6a_segs m spc STK -> stk_shz0 s6a_segs m' spc STK ->
  0 <= spc - STK -> 0 < STK -> spc <= 2 ^ 47 ->
  agree_out [(spc - STK, STK)] m m'.
Proof.
  intros m m' spc STK Hag Z0 Z1 H0 H1 H2 x Hx.
  pose proof (bv_unsigned_in_range 64 x) as BX. change (bv_modulus 64) with (2 ^ 64) in BX.
  unfold stk_shz0, shz0, Arr.u8ro, Mem.bytes_at in Z0, Z1.
  destruct Z0 as (A0 & A1 & A2). destruct Z1 as (B0 & B1 & B2). rewrite repeat_length in A1, A2, B1, B2.
  set (s0 := shadow_of (spc - STK)) in *. set (n := nshz (spc - STK) STK) in *.
  destruct (Z_lt_dec (bv_unsigned x) s0) as [L|L];
    [|destruct (Z_lt_dec (bv_unsigned x) (s0 + Z.of_nat n)) as [In|In]].
  - apply Hag. cbn [stk_out in_franges]. fold s0 n. intros [Hin|[Hin|[]]]; [apply Hx; left; exact Hin | lia].
  - (* a shadow byte of the window: 0 before and after *)
    pose proof (shadow_in_gap (spc - STK) ltac:(lia)) as G. fold s0 in G. unfold SHB in G.
    set (i := Z.to_nat (bv_unsigned x - s0)).
    assert (Hi : (i < n)%nat) by (subst i; lia).
    pose proof (A2 i Hi) as Ra. pose proof (B2 i Hi) as Rb. rewrite nth_error_repeat in Ra, Rb by exact Hi.
    assert (Ex : Mem.wa (s0 + Z.of_nat i) = x).
    { subst i. rewrite Z2Nat.id by lia. replace (s0 + (bv_unsigned x - s0)) with (bv_unsigned x) by lia.
      unfold Mem.wa. apply stdpp.bitvector.definitions.Z_to_bv_bv_unsigned. }
    rewrite Ex in Ra, Rb.
    change s6a_segs with DAUImg.psegs in Ra, Rb.
    rewrite (DAUImg.ref_mrd_overlay m x) in Ra by (unfold HIGHMEM_LO in G; lia).
    rewrite (DAUImg.ref_mrd_overlay m' x) in Rb by (unfold HIGHMEM_LO in G; lia).
    congruence.
  - apply Hag. cbn [stk_out in_franges]. fold s0 n. intros [Hin|[Hin|[]]]; [apply Hx; left; exact Hin | lia].
Qed.

Section KitA.
Variable ROM : (word -> option byte) -> Prop.
Variables (mem : word -> option byte) (S : Z) (p : ds_ptrs) (zp : zs_ptrs) (ds : deflate_state) (flush : Z) (ra : word) (sp K FR : Z).
Local Abbreviation W := (p_window p).
Local Abbreviation PV := (p_prev p).
Local Abbreviation HD := (p_head p).
Local Abbreviation PB := (p_pending_buf p).
Local Abbreviation strm := (p_strm p).
Local Abbreviation INP := (zp_in zp).
Local Abbreviation OUTB := (zp_out zp).
Local Abbreviation ws := (ds_w_size ds).
Local Abbreviation hs := (ds_hash_size ds).
Local Abbreviation lbs := (ds_lit_bufsize ds).
Local Abbreviation PBL := (ds_lit_bufsize ds * 4).
Local Abbreviation OLEN0 := (Z.of_nat (length (cs_out_rev (ds_strm ds)))).
Local Abbreviation AV0 := (cs_avail_out (ds_strm ds)).
Hypothesis HA : DKHA ROM mem S p zp ds flush ra sp K FR.
Let HH : DKH ROM mem S p zp ds flush ra sp K FR := dka_h _ _ _ _ _ _ _ _ _ _ _ HA.
Let HL : ZRH6a K mem S sp p zp ds := dsh_L _ _ _ _ _ _ _ _ _ _ _ HH.
Let HWF : DWF ds := dsh_wf _ _ _ _ _ _ _ _ _ _ _ HH.
Local Abbreviation AF := (AF6a S p zp ds sp K FR).
Local Abbreviation GDo := (GDo S p zp ds sp K FR).

(* the regions, each in LowMem or HighMem *)
Lemma regions_amem :
  amem_rng (sp - K) K /\ amem_rng S ds6_SIZE /\ amem_rng W (2 * ws) /\ amem_rng PV (2 * ws) /\ amem_rng HD (2 * hs)
  /\ amem_rng PB PBL /\ amem_rng strm zsl_SIZE /\ amem_rng OUTB (OLEN0 + AV0).
Proof.
  pose proof (zrh_band _ _ _ _ _ _ _ HL) as B. unfold zr_regions in B.
  repeat match type of B with Forall _ (_ :: _) => apply Forall_cons_iff in B; destruct B as [? B]; cbn [fst snd] in * end.
  repeat split; assumption.
Qed.

(* every byte DI lets a walk write lies in LowMem or HighMem *)
Lemma GDo_nogap : forall st x, in_franges (GDo st) x -> Z.of_nat (length (cs_out_rev st)) <= OLEN0 + AV0 ->
  x < SHB \/ HIGHMEM_LO <= x.
Proof.
  intros st x Hx Hle. pose proof regions_amem as (A0 & A1 & A2 & A3 & A4 & A5 & A6 & A7).
  pose proof (dsh_K _ _ _ _ _ _ _ _ _ _ _ HH) as HKF.
  unfold amem_rng, SHB, HIGHMEM_LO in *. unfold DeflKit6a.GDo in Hx. unfold ds6_SIZE, zsl_SIZE in *. cbn [in_franges] in Hx.
  lia.
Qed.

(* and outside the image *)
Lemma GDo_noimg : forall st x, in_franges (GDo st) x -> Z.of_nat (length (cs_out_rev st)) <= OLEN0 + AV0 ->
  ~ (IMG6A_LO <= x < IMG6A_HI).
Proof. intros st x Hx Hle Hi. exact (GDo_img _ _ _ _ _ _ _ _ _ _ _ HH st x Hx Hle Hi). Qed.

(** (B) the input's band, from ZRH6a: it holds at next_in = NULL, len = 0, where AF6a's window is guarded *)
Lemma regions_amem_in : amem_rng INP (arr_len (cs_input (ds_strm ds))).
Proof.
  pose proof (zrh_band _ _ _ _ _ _ _ HL) as B. unfold zr_regions in B.
  repeat match type of B with Forall _ (_ :: _) => apply Forall_cons_iff in B; destruct B as [? B]; cbn [fst snd] in * end.
  assumption.
Qed.

(** AF across any change at LowMem / HighMem addresses outside the image *)
Lemma AF_agree_gen : forall (Fc : franges) (m m' : word -> option byte),
  AF m -> agree_out Fc m m' -> (forall x, in_franges Fc x -> x < SHB \/ HIGHMEM_LO <= x) ->
  (forall x, in_franges Fc x -> ~ (IMG6A_LO <= x < IMG6A_HI)) ->
  AF m'.
Proof.
  intros Fc m m' (RTC & H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & TB & HI & WW & WPB & WOUT & WIN) Hag NG NIx.
  pose proof regions_amem as (A0 & A1 & A2 & A3 & A4 & A5 & A6 & A7).
  pose proof HWF as HWF'. pose proof (wf_wsz _ HWF') as Wws. pose proof (wf_hsz _ HWF') as Whs. pose proof (wf_lbs _ HWF') as Wlbs.
  pose proof (dka_fr _ _ _ _ _ _ _ _ _ _ _ HA) as HFK. pose proof (dsh_K _ _ _ _ _ _ _ _ _ _ _ HH) as HKF.
  unfold amem_rng, SHB, HIGHMEM_LO in A0, A1, A2, A3, A4, A5, A6, A7. unfold ds6_SIZE, zsl_SIZE in *.
  unfold AF6a. split; [exact (rt_cellsA_agree Fc m m' RTC Hag NIx)|].
  split; [|split; [|split; [|split; [|split; [|split; [|split; [|split; [|split; [|split; [|split; [|split; [|split]]]]]]]]]]]].
  - eapply shz0_agree; [exact Hag | | exact H1]; apply nogap_apart_shadow; [exact NG | | | ]; unfold ds6_SIZE; lia.
  - eapply shz0_agree; [exact Hag | | exact H2]; apply nogap_apart_shadow; [exact NG | | | ]; lia.
  - eapply shz0_agree; [exact Hag | | exact H3]; apply nogap_apart_shadow; [exact NG | | | ]; lia.
  - eapply shz0_agree; [exact Hag | | exact H4]; apply nogap_apart_shadow; [exact NG | | | ]; lia.
  - eapply shz0_agree; [exact Hag | | exact H5]; apply nogap_apart_shadow; [exact NG | | | ]; lia.
  - eapply shz0_agree; [exact Hag | | exact H6]; apply nogap_apart_shadow; [exact NG | | | ]; unfold zsl_SIZE; lia.
  - intros P' len' HP1 HP2 Hpos. eapply shz_agree; [ | exact Hpos | exact Hag | | exact (H7 P' len' HP1 HP2 Hpos)]; [lia |].
    apply nogap_apart_shadow; [exact NG | | | ]; lia.
  - eapply stk_shz0_agree; [exact Hag | | exact H8]; apply nogap_apart_shadow; [exact NG | | | ]; lia.
  - destruct TB as (T1 & T2 & T3). unfold ck_tabs_shz0.
    split; [|split].
    + eapply shz0_agree; [exact Hag | | exact T1]; apply nogap_apart_shadow; [exact NG | lia | lia | lia].
    + eapply shz0_agree; [exact Hag | | exact T2]; apply nogap_apart_shadow; [exact NG | lia | lia | lia].
    + eapply shz0_agree; [exact Hag | | exact T3]; apply nogap_apart_shadow; [exact NG | lia | lia | lia].
  - intros P' len' HP1 HP2 Hpos.
    pose proof (WIN ltac:(lia)) as (AIN & _). unfold amem_rng, SHB, HIGHMEM_LO in AIN.
    eapply shz_agree; [ | exact Hpos | exact Hag | | exact (HI P' len' HP1 HP2 Hpos)]; [lia |].
    apply nogap_apart_shadow; [exact NG | | | ]; lia.
  - exact (rwin_agree Fc m m' _ _ WW Hag NG).
  - exact (rwin_agree Fc m m' _ _ WPB Hag NG).
  - exact (rwin_agree Fc m m' _ _ WOUT Hag NG).
  - intros Hl. exact (rwin_agree Fc m m' _ _ (WIN Hl) Hag NG).
Qed.

(** AF across any change confined to GDo *)
Lemma AF_agree : forall (Fc : franges) st (m m' : word -> option byte),
  AF m -> agree_out Fc m m' -> (forall x, in_franges Fc x -> in_franges (GDo st) x) ->
  Z.of_nat (length (cs_out_rev st)) <= OLEN0 + AV0 ->
  AF m'.
Proof.
  intros Fc st m m' HAF Hag HG Hle. apply (AF_agree_gen Fc m m' HAF Hag).
  - intros x Hx. exact (GDo_nogap st x (HG x Hx) Hle).
  - intros x Hx. exact (GDo_noimg st x (HG x Hx) Hle).
Qed.

(* and inside the output buffer, at any length (the stream's output grows into it) *)
Lemma AF_wbytes_out : forall (m : word -> option byte) (b : Z) bs,
  AF m -> OUTB <= b -> b + Z.of_nat (length bs) <= OUTB + (OLEN0 + AV0) ->
  AF (wbytes m (zw b) bs).
Proof.
  intros m b bs HAF Hb0 Hb1. pose proof regions_amem as (_ & _ & _ & _ & _ & _ & _ & A7).
  pose proof (zrh_O _ _ _ _ _ _ _ HL) as HO. unfold amem_rng, SHB, HIGHMEM_LO in A7.
  apply (AF_agree_gen [(b, Z.of_nat (length bs))] m); [exact HAF | | | ].
  - apply agree_out_wbytes; [apply agree_out_refl | lia | lia | apply sub_franges_here; lia].
  - intros x [Hx|[]]. unfold SHB, HIGHMEM_LO. lia.
  - intros x [Hx|[]] Hi. apply (zrh_img _ _ _ _ _ _ _ HL x); [| exact Hi].
    unfold ZRF. cbn [in_franges]. do 7 right. left. lia.
Qed.

(* a store inside GDo keeps AF *)
Lemma AF_wbytes : forall st (m : word -> option byte) (b : Z) bs,
  AF m -> 0 <= b -> b + Z.of_nat (length bs) <= 2 ^ 64 ->
  sub_franges (GDo st) b (Z.of_nat (length bs)) -> Z.of_nat (length (cs_out_rev st)) <= OLEN0 + AV0 ->
  AF (wbytes m (zw b) bs).
Proof.
  intros st m b bs HAF Hb0 Hb1 HG Hle.
  apply (AF_agree [(b, Z.of_nat (length bs))] st m); [exact HAF | | | exact Hle].
  - apply agree_out_wbytes; [apply agree_out_refl | lia | lia | apply sub_franges_here; lia].
  - intros x [Hx|[]]. apply HG. lia.
Qed.

Local Ltac apartF i j H :=
  pose proof (apart_ij _ _ _ _ _ _ _ _ _ _ _ HH i j ltac:(lia) ltac:(lia)) as H;
  unfold apart, zr_regions in H; cbn [nth fst snd] in H; unfold ds6_SIZE, dsl_SIZE, zsl_SIZE in H.

(** DI across a change inside the free stack window (a callee's stack writes) *)
Lemma DI_agree6a : forall m1 M M' X (Fc : franges),
  DI ROM mem S p zp ds sp K FR m1 M X -> agree_out Fc M M' ->
  (forall x, in_franges Fc x -> sp - K <= x < sp - FR) ->
  (forall x : word, in_franges Fc (bv_unsigned x) -> M x <> None) ->
  (forall x, M x <> None -> M' x <> None) ->
  DI ROM mem S p zp ds sp K FR m1 M' X.
Proof.
  intros m1 M M' X Fc HDI Hag HFc HM HGR.
  pose proof HDI as (HB & HR & HS3).
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN).
  pose proof (dsh_K _ _ _ _ _ _ _ _ _ _ _ HH) as HKF.
  pose proof HR as (_ & _ & _ & _ & _ & _ & _ & HC). pose proof HC as (Lw & Lp & Lh & Ein & Eout & Hao & Hol).
  apartF 0%nat 1%nat Ap1. apartF 0%nat 2%nat Ap2. apartF 0%nat 3%nat Ap3. apartF 0%nat 4%nat Ap4.
  apartF 0%nat 5%nat Ap5. apartF 0%nat 6%nat Ap6. apartF 0%nat 7%nat Ap7. apartF 0%nat 8%nat Ap8.
  split; [|split; [|exact HS3]].
  - eapply BR_agree_far; [exact (BRH_d _ _ _ _ _ _ _ _ _ _ _ HH) | exact HB | exact Hag | | | | exact HGR].
    + intros x Hx. specialize (HFc x Hx). unfold DeflKit6a.Fd, ZRF. cbn [in_franges]. left. lia.
    + intros x Hx Hin. specialize (HFc x Hin). unfold dsl_SIZE in Hx. lia.
    + intros x Hx Hin. specialize (HFc x Hin). lia.
  - eapply (RZ_agree _ _ _ _ _ _ _ _ _ _ _ HH m1 M M' _ _ _ _ Fc HR Hag).
    + intros x Hx. specialize (HFc x Hx). unfold DeflKit6a.GDo. cbn [in_franges]. left. lia.
    + exact HM.
    + intros x Hx Hin. specialize (HFc x Hin). lia.
    + intros x Hx Hin. specialize (HFc x Hin). lia.
    + intros x Hx Hin. specialize (HFc x Hin). lia.
    + intros x Hx Hin. specialize (HFc x Hin). lia.
    + intros x Hx Hin. specialize (HFc x Hin). lia.
    + intros x Hx Hin. specialize (HFc x Hin). lia.
    + exact HGR.
Qed.

(** _tr_flush_bits from a walk whose sp is spc (inside the free window, with room for its 16-byte frame) *)
Definition Fbits6a (spc : Z) : franges := [(S, ds6_SIZE); (PB, PBL); (spc - FB_FRAME6a, FB_FRAME6a)].

Section Bits.
Hypothesis TFBITS : tr_flush_bits_run6a.

Lemma call_bits6a : forall regs m1 m X (ra' : word) (spc : Z),
  DI ROM mem S p zp ds sp K FR m1 m X -> AF m -> ret_ok ra' -> BINV PBL X -> ds_pending (tr_flush_bits X) <= PBL ->
  sp - K + FB_FRAME6a <= spc <= sp - FR ->
  getr regs 10 = zw S -> getr regs 1 = ra' -> getr regs 2 = zw spc ->
  exists R m',
    msteps s6a_segs (mkst regs ((waddr! AddrAU.f__tr_flush_bits) : word) m s6a_rom) (mkst R ra' m' s6a_rom)
    /\ DI ROM mem S p zp ds sp K FR m1 m' (tr_flush_bits X) /\ AF m'
    /\ (forall r : reg, reg_in r FB_CLOB6a = false -> getr R r = getr regs r)
    /\ agree_out (Fbits6a spc) m m'.
Proof.
  intros regs m1 m X ra' spc HDI HAF Hret HBI Hroom Hspc P10 P1 P2.
  pose proof HDI as (HB & HR & (Ews & Ehs & Elbs)).
  pose proof (BR_out _ _ _ _ _ _ _ _ _ _ _ HB) as (Hsc & Har & Hlens & Hpend & HagF & MS & MP & HGR0).
  pose proof HR as (Cw & Cp & Ch & Zs & Zi & Zo & (HRC & HRD & HAG & MF & HGR) & HC).
  pose proof HC as (Lw & Lp & Lh & Ein & Eout & Hao & Hol).
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN).
  pose proof regions_amem as (A0 & A1 & A2 & A3 & A4 & A5 & A6 & A7).
  pose proof (dsh_K _ _ _ _ _ _ _ _ _ _ _ HH) as HKF. pose proof (dka_hi _ _ _ _ _ _ _ _ _ _ _ HA) as HHI.
  pose proof (wf_lbs _ HWF) as Wlbs. unfold FB_FRAME6a in Hspc.
  pose proof HAF as (RTC & H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & _). pose proof (proj1 RTC) as SB.
  apartF 0%nat 1%nat Ap01. apartF 0%nat 5%nat Ap05.
  assert (HLc : BRH (Fbits6a spc) S p PBL).
  { pose proof (BRH_d _ _ _ _ _ _ _ _ _ _ _ HH) as (Ap1 & Ap2 & Ap3 & _). unfold BRH, Fbits6a.
    split; [exact Ap1|]. split; [exact Ap2|]. split; [exact Ap3|]. unfold ds6_SIZE, dsl_SIZE.
    split; [apply sub_franges_here; lia|]. split; [apply sub_franges_here; lia|]. split; [apply sub_franges_here; lia|].
    apply sub_franges_later; apply sub_franges_here; lia. }
  assert (HCF : call_frame (Fbits6a spc) m S PB PBL spc FB_FRAME6a).
  { unfold call_frame, Fbits6a, FB_FRAME6a, dsl_SIZE. split; [lia|]. split.
    { do 2 apply sub_franges_later. apply sub_franges_here; lia. }
    split; [intros x Hx; apply MF; lia|]. split; lia. }
  destruct (TFBITS (Fbits6a spc) m m S p PBL X ra' regs spc HLc Hret
              (BR_self s6a_segs AddrAU.d_static_l_desc AddrAU.d_static_d_desc AddrAU.d_static_bl_desc _ (Fbits6a spc) _ _ _ _ _ _ HB)
              HBI Hroom (UBT_d _ _ _ _ _ _ _ _ _ _ _ HH) SB H1 H5 A1 A5
              ltac:(lia) HCF ltac:(unfold FB_FRAME6a, HIGHMEM_LO in *; lia) ltac:(lia) P10 P1 P2)
    as (R & m' & Hms & HB' & Hfr). unfold A6A_TR_FLUSH_BITS in Hms. symex_pc_lit_in Hms.
  destruct (BR_back s6a_segs AddrAU.d_static_l_desc AddrAU.d_static_d_desc AddrAU.d_static_bl_desc
              (DeflKit6a.Fd S p zp ds sp K) (Fbits6a spc) mem S p PBL m m' X _ HB HB') as [HB2 Hag].
  { unfold Fbits6a, FB_FRAME6a. intros x [Hx|[Hx|[Hx|[]]]]; cbn in Hx; unfold DeflKit6a.Fd, ZRF; cbn [in_franges];
      unfold ds6_SIZE, dsl_SIZE in *; lia. }
  pose proof (BR_out _ _ _ _ _ _ _ _ _ _ _ HB') as (_ & _ & _ & _ & _ & _ & _ & HGR').
  assert (FG : forall x, in_franges (Fbits6a spc) x -> in_franges (DeflKit6a.GDo S p zp ds sp K FR (ds_strm X)) x).
  { unfold Fbits6a, FB_FRAME6a. intros x [Hx|[Hx|[Hx|[]]]]; cbn in Hx; unfold DeflKit6a.GDo; cbn [in_franges];
      unfold ds6_SIZE, dsl_SIZE in *; lia. }
  exists R, m'. split; [exact Hms|]. split; [| split; [| split; [exact Hfr | exact Hag]]].
  - pose proof (tr_flush_bits_nobits X) as En. unfold ds_nobits, ds_sizes in En.
    injection En as Ew Ep Eh Est Esz1 Esz2 Esz3 _ _.
    split; [exact HB2|]. split; [| rewrite Esz1, Esz2, Esz3; exact (conj Ews (conj Ehs Elbs))].
    rewrite Ew, Ep, Eh, Est.
    eapply (RZ_agree _ _ _ _ _ _ _ _ _ _ _ HH m1 m m' _ _ _ _ (Fbits6a spc) HR Hag); try exact HGR'.
    + exact FG.
    + unfold Fbits6a, FB_FRAME6a. intros x [Hx|[Hx|[Hx|[]]]]; cbn in Hx; [apply MS; exact Hx | apply MP; exact Hx | apply MF; lia].
    + apartF 1%nat 2%nat Ap12. apartF 2%nat 5%nat Ap25. apartF 0%nat 2%nat Ap02.
      unfold Fbits6a, FB_FRAME6a, ds6_SIZE, dsl_SIZE. intros x Hx [Hin|[Hin|[Hin|[]]]]; cbn in Hin; lia.
    + apartF 1%nat 3%nat Ap13. apartF 3%nat 5%nat Ap35. apartF 0%nat 3%nat Ap03.
      unfold Fbits6a, FB_FRAME6a, ds6_SIZE, dsl_SIZE. intros x Hx [Hin|[Hin|[Hin|[]]]]; cbn in Hin; lia.
    + apartF 1%nat 4%nat Ap14. apartF 4%nat 5%nat Ap45. apartF 0%nat 4%nat Ap04.
      unfold Fbits6a, FB_FRAME6a, ds6_SIZE, dsl_SIZE. intros x Hx [Hin|[Hin|[Hin|[]]]]; cbn in Hin; lia.
    + apartF 1%nat 6%nat Ap16. apartF 5%nat 6%nat Ap56. apartF 0%nat 6%nat Ap06.
      unfold Fbits6a, FB_FRAME6a, ds6_SIZE, dsl_SIZE. intros x Hx [Hin|[Hin|[Hin|[]]]]; cbn in Hin; lia.
    + apartF 1%nat 8%nat Ap18. apartF 5%nat 8%nat Ap58. apartF 0%nat 8%nat Ap08.
      unfold Fbits6a, FB_FRAME6a, ds6_SIZE, dsl_SIZE. intros x Hx [Hin|[Hin|[Hin|[]]]]; cbn in Hin; lia.
    + apartF 1%nat 7%nat Ap17. apartF 5%nat 7%nat Ap57. apartF 0%nat 7%nat Ap07.
      unfold Fbits6a, FB_FRAME6a, ds6_SIZE, dsl_SIZE. intros x Hx [Hin|[Hin|[Hin|[]]]]; cbn in Hin; lia.
  - eapply (AF_agree (Fbits6a spc) (ds_strm X) m m' HAF Hag FG). lia.
Qed.
End Bits.

(** __asan_memcpy(out + olen, pending_buf + pending_out, n), flush_pending's copy, from a walk whose sp is spc: the
    memory ends as memcpy's write of the n bytes, except inside the runtime's 4 KiB stack window below spc *)
Section AMem.
Hypothesis AMEMCPY : asan_memcpy_run6a.

Lemma call_amc6a : forall regs m1 m X (n : nat) (ra' : word) (spc : Z),
  DI ROM mem S p zp ds sp K FR m1 m X -> AF m -> ret_ok ra' ->
  0 <= ds_pending_out X -> ds_pending_out X + Z.of_nat n <= PBL ->
  Z.of_nat n <= cs_avail_out (ds_strm X) ->
  sp - K + AM_STK <= spc <= sp - FR ->
  getr regs 1 = ra' -> getr regs 2 = zw spc ->
  getr regs 10 = zw (OUTB + Z.of_nat (length (cs_out_rev (ds_strm X)))) ->
  getr regs 11 = zw (PB + ds_pending_out X) -> getr regs 12 = zw (Z.of_nat n) ->
  exists R m',
    msteps s6a_segs (mkst regs ((waddr! AddrAU.f___asan_memcpy) : word) m s6a_rom) (mkst R ra' m' s6a_rom)
    /\ agree_out [(spc - AM_STK, AM_STK)]
         (wbytes m (zw (OUTB + Z.of_nat (length (cs_out_rev (ds_strm X)))))
            (fbytes (arr_get (ds_pending_buf X)) (ds_pending_out X) n)) m'
    /\ getr R 10 = zw (OUTB + Z.of_nat (length (cs_out_rev (ds_strm X)))) /\ getr R 2 = zw spc
    /\ (forall r : reg, reg_in r asan_mem_clob = false -> getr R r = getr regs r)
    /\ (forall x, m x <> None -> m' x <> None).
Proof.
  intros regs m1 m X n ra' spc HDI HAF Hret Hpo0 Hpo1 Hla Hspc P1 P2 P10 P11 P12.
  set (olen := Z.of_nat (length (cs_out_rev (ds_strm X)))) in *.
  set (bs := fbytes (arr_get (ds_pending_buf X)) (ds_pending_out X) n).
  pose proof HDI as (HB & HR & (Ews & Ehs & Elbs)). pose proof HR as (_ & _ & _ & _ & _ & _ & HM & HC).
  pose proof HC as (Lw & Lp & Lh & Ein & Eout & Hao & Hol). pose proof HM as (_ & _ & _ & MF & HGR).
  pose proof HB as (_ & _ & _ & Hpb & Epbl & _).
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN).
  pose proof regions_amem as (A0 & A1 & A2 & A3 & A4 & A5 & A6 & A7).
  pose proof (dsh_K _ _ _ _ _ _ _ _ _ _ _ HH) as HKF. pose proof (dka_fr _ _ _ _ _ _ _ _ _ _ _ HA) as HFK.
  pose proof (wf_lbs _ HWF) as Wlbs.
  pose proof HAF as (RTC & H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & TB & HI & WW & WPB & WOUT & WIN).
  pose proof HR as (_ & _ & _ & _ & _ & _ & (_ & HRD & _) & _).
  pose proof (proj2 (dsh_roml _ _ _ _ _ _ _ _ _ _ _ HH) m HRD) as HMI.
  pose proof (dka_hi _ _ _ _ _ _ _ _ _ _ _ HA) as HHI.
  pose proof (mapped_i _ _ _ _ _ _ _ _ _ _ _ HH 7 ltac:(lia)) as M7. unfold ZRF in M7. cbn [nth fst snd] in M7.
  apartF 5%nat 7%nat Ap57. apartF 0%nat 7%nat Ap07. apartF 0%nat 5%nat Ap05.
  unfold amem_rng, SHB, HIGHMEM_LO in A0, A5, A7. unfold HIGHMEM_LO in HHI. unfold AM_STK in *.
  assert (HSW : stk_shz0 s6a_segs m spc 4096).
  { unfold stk_shz0 in *. eapply shz0_sub; [exact H8 | lia | lia | lia | lia]. }
  destruct (AMEMCPY m regs (OUTB + olen) (PB + ds_pending_out X) n bs ra' spc
              ltac:(subst bs; apply (cells_rdn s6a_segs m PB PBL); [exact Hpb | lia | lia | lia | lia])
              ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)
              ltac:(intros x Hx; apply HGR; apply M7; lia)
              ltac:(intros Hn; split;
                      [ apply shz0_shz; [lia | lia | eapply shz0_sub; [exact H5 | lia | lia | lia | lia]]
                      | split; [apply H7; lia|]; split;
                        [ apply (asan_win_rwin m PB PBL); [exact WPB | lia | lia | lia | lia]
                        | apply (asan_win_rwin m OUTB (OLEN0 + AV0)); [exact WOUT | lia | lia | lia | lia] ] ])
              RTC HMI ltac:(unfold HIGHMEM_LO, AM_STK; lia) ltac:(lia) HSW ltac:(intros x Hx; apply MF; unfold AM_STK in Hx; lia)
              ltac:(unfold AM_STK; lia) ltac:(unfold AM_STK; lia) Hret P1 P2 P10 P11 P12)
    as (R & m' & Hms & R10 & R2 & Hfr & Hag & HSW' & HGR' & HMI').
  replace (zw AddrAU.f___asan_memcpy) with ((waddr! AddrAU.f___asan_memcpy) : word) in Hms by (apply bv_eq; reflexivity).
  (* the window's shadow is zero before (memcpy writes outside it) and after, so only the window changed *)
  assert (HSW0 : stk_shz0 s6a_segs (wbytes m (zw (OUTB + olen)) bs) spc 4096).
  { unfold stk_shz0 in *.
    assert (LB : Z.of_nat (length bs) = Z.of_nat n) by (subst bs; rewrite fbytes_length; reflexivity).
    assert (AGW : agree_out [(OUTB + olen, Z.of_nat (length bs))] m (wbytes m (zw (OUTB + olen)) bs)).
    { apply agree_out_wbytes; [apply agree_out_refl | lia | lia | apply sub_franges_here; lia]. }
    eapply shz0_agree; [exact AGW | | exact HSW].
    apply nogap_apart_shadow; [ | lia | lia | lia].
    intros x [Hx|[]]. unfold SHB, HIGHMEM_LO. lia. }
  exists R, m'. split; [exact Hms|]. split.
  - apply (stk_out_tighten _ _ spc 4096 Hag HSW0 HSW'); lia.
  - split; [exact R10|]. split; [exact R2|]. split; [exact Hfr|].
    intros x Hx. apply HGR'. exact Hx.
Qed.
End AMem.

End KitA.
End FXG.
