(*                                (                        ;                    assignment,        route   ; AU r2 = the
   ASan+UBSan pin, lps         ): D17b/DUAU/Tr2/Zi/A_igdwA.v = the AU RELABEL of the green ASan r2 text
                             md5                                  (placed in      ) by                                        
   (          2646537a): path rewrites 9, AddrA. 5, DAImg. 0; REVIEW lines 1 (REVIEW-VOCAB=1: the ArmStmtA import; the text
   uses only ArmStmtA.ab3_addr / ab3_size, image-free projections that the AU ArmStmtA defines; checked by the .glob R lines
   and                      ). Walk-free composition: it names no zlib function. The inflateGetDictionary walk it uses is
                       of this claim (the placed AU          's proof over the ADDITIVE statement                    , whose
   runtime bound AGD_RT_HI2 = AddrAU.d__ZN6__asan11kHighMemEndE + 24 lies below dsl.c's statics band; the placed
   A_igdStmt.AGD_RT_HI = AddrAU.seg3_hi = AddrAU.img_hi lies above it and excluded the band case of stmtA2;                
   option (B),          ). Proves the placed AU statements A_igdwStmtGD.inflateGetDictionary_stmtA2 (igdw_okA2) and
   A_igdwStmt.inflateGetDictionary_stmtA (igdw_okA). PROVISIONAL (    ) over this claim's published AU Zi/A_irwPureA,
   Zi/A_igdStmt2 and Zi/A_igdF2. Hand edits after the relabel (proof only;                       , counts asserted; the AU
   statements are the placed ones): (1) the intros name the AU stmtA2's extra premise `lp mod 4 = 0` (LPA4), which the
   ASan stmtA2 lacks; (2) the AU frame of inflateGetDictionary is 80 bytes, not 64: rk_openA's frame argument, shStkF and
   the memcpy stack window (SP - 80 - 4096; 80 + 4096); (3) the walk call A_igdF.agdA_ok -> A_igdF2.agdA2_ok, and
   A_igdStmt.agd_apart / AGD_RT_HI -> A_igdStmt2.agd_apart2 / AGD_RT_HI2 in the three walk-premise blocks; (4) the
   dictLength block carries the AU agdA's `L mod 4 = 0` (from LPA4); (5) Zi Require: + A_igdStmt2 A_igdF2. Statements kept
   word for word. Symbol plus offset only. *)
(*                               r2 port (ASan pin         ) of 11-15 D17b/DUA/Zi/A_igdwA.v (       , md5                                 ) by               (no change) +             ; bundle claim                 Walked code (in A_igdF) inflateGetDictionary: 158 instructions, the same instructions in r2 and 11-15 up to relocation (objdump: only pc-relative auipc / ld / add offsets differ). No literal values. ONE proof edit (           /            ): it proves the NEW sibling A_igdwStmtGD.inflateGetDictionary_stmtA2 (dp / lp above the image OR inside dsl.c's statics band) as igdw_okA2; the old edition igdw_okA is A_igdwStmtGD.inflateGetDictionary_stmtA2_to igdw_okA2. The walk uses only lower bounds of dp / lp, and both cases give AddrAU.d_fa_n <= dp, lp. *)
(*        (ASan arm 17 [inf_getdict],           item 3b;           ): THE PROOF of A_igdwStmt.inflateGetDictionary_stmtA
   (r1,          's        FIT) from pc-inflate's machine piece A_igdF.agdA_ok; __asan_memcpy is the Section's
   CalleeR6a.asan_memcpy_run6aR, as arm 7 takes it.
   - the call's premises open the representation at its SEQ twin (A_irwPureA.rk_openA at the 64-byte frame: geometry,
     footprint, the stack window's zero shadow); the live stream (A_leafStmt.alfA_live) and whave / wnext / window from
     the struct's cells (A_pureA.pure_openP's reads);
   - the window: WDW (through SEQ) gives 0 <= wnext <= whave and a window when whave <> 0; CAR (WCL, LXSw, wbits <= 15)
     gives it 2^8 .. 2^15 bytes, so its shz is a shz0 and its bytes [wbs] fit the 32 KiB buffer;
   - the post: __asan_memcpy's stack-window shadow dropped from the write set (zero before and after); the stream kept
     at its witnesses (ZiRepLawsA.srep_infA_at_keep); the dictionary's first whave bytes are the model's d (the twin's
     window agrees with ist's below whave), the rest the old junk (ZdGetDictA2.agd_twinA's shape). NEW. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface InflateState Inflate InflateApi2 InflateIeq InflateCarDef.
Import -(notations) ZIface InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame FP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Mem CellBridge MState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require MemRel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanCtrl Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA StackA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Segs6a RtCellsA Callee6a CalleeF6a CalleeR6a GlobShzA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S Require ISLayout.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ZRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require LibRepA A_u32.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_hookStmt ZiRepA ZiRepLawsA A_isyncKitA A_rkKitA A_leafStmt A_irwStmt A_pureA A_irwPureA A_igdStmt A_igdF A_igdwStmt A_igdwStmtGD A_igdStmt2 A_igdF2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ArmStmtA.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation ablk3 := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr * Z * Z)%type.
Local Notation wz z := (Z_to_bv 64 z).
Local Notation ZA0 := (ZRepA.hka_za ZRepA.HKA_FA).
Local Notation ZF0 := (ZRepA.hka_zf ZRepA.HKA_FA).

(** every disjunction hidden from lia (it case-splits each visible one); unhidden only where needed *)
Local Ltac hide H := let T := type of H in change (id T) in H.
Local Ltac unhide H := unfold id in H.

(** ** small facts *)
(** a one-byte E1 cell as a byte block (ZdGetDictA2.byte_of_cellA's) *)
Lemma byte_of_cellW : forall (m : mem) a v, MemRel.cell psegs m a 1 v -> 0 <= a -> a + 1 <= 2^64 ->
  bytes_at psegs m a [Z_to_bv 8 v].
Proof.
  intros m a v C H0 H1. apply CellBridge.cell_ov in C.
  apply (CellBridge.ov_bytes_at psegs m [Z_to_bv 8 v] a H0 ltac:(cbn; lia)). exact C.
Qed.

(** a slice of the window's byte cells as one byte block (ZdGetDictA2.win_bytesA's) *)
Lemma win_bytesW : forall (m : mem) P (w : arr) n off,
  (forall i, 0 <= i < arr_len w -> MemRel.cell psegs m (P + 1 * i) 1 (arr_get w i)) ->
  0 <= off -> off + Z.of_nat n <= arr_len w -> 0 <= P -> P + arr_len w <= 2^64 ->
  bytes_at psegs m (P + off) (Stdio.to_bytes (arr_slice_nat w off n)).
Proof.
  intros m P w n. induction n as [|n IH]; intros off C H0 H1 HP HPw.
  - cbn. split; [lia|]. split; [cbn; lia|]. intros i Hi. cbn in Hi. lia.
  - cbn [arr_slice_nat]. unfold Stdio.to_bytes. cbn [map].
    change (Z_to_bv 8 (arr_get w off) :: map (Z_to_bv 8) (arr_slice_nat w (off + 1) n))
      with ([Z_to_bv 8 (arr_get w off)] ++ map (Z_to_bv 8) (arr_slice_nat w (off + 1) n)).
    apply (proj2 (bytes_at_app psegs m (P + off) _ _)). split.
    + apply byte_of_cellW; [replace (P + off) with (P + 1 * off) by lia; apply C; lia | lia | lia].
    + cbn [length]. replace (P + off + Z.of_nat 1) with (P + (off + 1)) by lia. apply IH; [exact C | lia | lia | lia | lia].
Qed.

(** the whole window as one writable byte cell *)
Lemma win_cellsW : forall (m : mem) P (w : arr),
  (forall i, 0 <= i < arr_len w -> MemRel.cell psegs m (P + 1 * i) 1 (arr_get w i)) ->
  Mem.wr_at psegs m P (arr_len w) -> 0 <= arr_len w -> 0 <= P -> P + arr_len w <= 2^64 ->
  rw_cells psegs m P [CB (Z.to_nat (arr_len w)) (Stdio.to_bytes (arr_slice_nat w 0 (Z.to_nat (arr_len w))))].
Proof.
  intros m P w C WR L0 P0 P1.
  pose proof (win_bytesW m P w (Z.to_nat (arr_len w)) 0 C ltac:(lia) ltac:(lia) P0 P1) as B. rewrite Z.add_0_r in B.
  split; [split|].
  - cbn [cells_wf cell_wf]. split; [| exact I]. unfold Stdio.to_bytes. rewrite length_map, arr_slice_nat_length.
    reflexivity.
  - cbn [cells_bytes cbytes]. rewrite app_nil_r. exact B.
  - cbn [cells_size csize]. rewrite Nat.add_0_r, Z2Nat.id by lia. exact WR.
Qed.

(** two byte cells side by side as one list, and the empty cell (ZdGetDictA2's rw_CB_joinA / rw_CB0A) *)
Lemma rw_CB_joinW : forall (m : mem) a n1 n2 l1 l2,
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

Lemma rw_CB0W : forall (m : mem) a, 0 <= a <= 2^64 -> rw_cells psegs m a [CB 0 []].
Proof.
  intros m a H. split; [split|].
  - cbn. split; [reflexivity | exact I].
  - cbn [cells_bytes cbytes]. split; [lia|]. split; [cbn; lia|]. intros i Hi. cbn in Hi. lia.
  - cbn [cells_size csize]. split; [lia|]. split; [cbn; lia|]. intros i Hi. cbn in Hi. lia.
Qed.

(** slices of a slice; slices of two arrays that agree on them; a slice's byte range *)
Lemma slice_firstnW : forall (w : arr) ofs n k, (k <= n)%nat -> firstn k (arr_slice_nat w ofs n) = arr_slice_nat w ofs k.
Proof.
  intros w ofs n k. revert ofs n. induction k as [|k IH]; intros ofs n Hk; [reflexivity|].
  destruct n as [|n]; [lia|]. cbn [arr_slice_nat firstn]. rewrite IH by lia. reflexivity.
Qed.

Lemma slice_skipnW : forall (w : arr) ofs n o, (o <= n)%nat ->
  skipn o (arr_slice_nat w ofs n) = arr_slice_nat w (ofs + Z.of_nat o) (n - o).
Proof.
  intros w ofs n o. revert ofs n. induction o as [|o IH]; intros ofs n Ho.
  - rewrite Z.add_0_r, Nat.sub_0_r. reflexivity.
  - destruct n as [|n]; [lia|]. cbn [arr_slice_nat skipn Nat.sub]. rewrite IH by lia.
    replace (ofs + 1 + Z.of_nat o) with (ofs + Z.of_nat (S o)) by lia. reflexivity.
Qed.

Lemma slice_extW : forall (a b : arr) ofs n, (forall i, ofs <= i < ofs + Z.of_nat n -> arr_get a i = arr_get b i) ->
  arr_slice_nat a ofs n = arr_slice_nat b ofs n.
Proof.
  intros a b ofs n. revert ofs. induction n as [|n IH]; intros ofs H; cbn [arr_slice_nat]; [reflexivity|].
  rewrite (H ofs) by lia. rewrite (IH (ofs + 1)); [reflexivity|]. intros i Hi. apply H. lia.
Qed.

Lemma slice_bytesW : forall (w : arr) n off, (forall i, off <= i < off + Z.of_nat n -> 0 <= arr_get w i < 256) ->
  Forall (fun b => 0 <= b < 256) (arr_slice_nat w off n).
Proof.
  intros w n. induction n as [|n IH]; intros off H; cbn [arr_slice_nat]; constructor.
  - apply H. lia.
  - apply IH. intros i Hi. apply H. lia.
Qed.

(** two ranges apart, from a pointwise exclusion; a block's addresses in the stream's block footprint *)
Lemma apart_ptW : forall (P : Z -> Prop) c k X n, 0 < k -> 0 < n ->
  (forall a, c <= a < c + k -> ~ P a) -> (forall a, X <= a < X + n -> P a) -> c + k <= X \/ X + n <= c.
Proof.
  intros P c k X n K0 N0 H1 H2.
  destruct (Z_le_gt_dec (c + k) X) as [E|E]; [left; exact E|].
  destruct (Z_le_gt_dec (X + n) c) as [E'|E']; [right; exact E'|].
  exfalso. apply (H1 (Z.max c X)); [lia| apply H2; lia].
Qed.

Lemma fp_coverW : forall (L : N -> option ablk3) ids b blk X n, In b ids -> L b = Some blk ->
  ab3_addr blk <= X -> X + n <= ab3_addr blk + ab3_size blk ->
  forall a, X <= a < X + n -> LibRepA.fp_blksA L ids a.
Proof. intros L ids b blk X n Hb Lb H1 H2 a Ha. exists b, blk. split; [exact Hb|]. split; [exact Lb| lia]. Qed.

(** a 4-byte range's shadow has at least one byte *)
Lemma nshz4W : forall P, 0 <= P -> 1 <= Z.of_nat (nshz P 4).
Proof.
  intros P HP. unfold nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
  pose proof (Z.div_le_mono P (P + 4 - 1) 8 ltac:(lia) ltac:(lia)). lia.
Qed.

(** a write set loses a shadow range that is zero before and after (ZdSetDictA6.munch_drop_shA's, through
    A_irwPureA.shz0_bothR) *)
Lemma munch_drop_shW : forall W (m m' : mem) a n,
  munch (W ++ [(shadow_of a, shadow_of a + Z.of_nat (nshz a n))]) m m' -> shz0 psegs m a n -> shz0 psegs m' a n ->
  AddrAU.img_hi <= shadow_of a -> munch W m m'.
Proof.
  intros W m m' a n MU H H' HI x Hx.
  destruct (Z_lt_le_dec (bv_unsigned x) (shadow_of a)) as [L|L];
    [| destruct (Z_lt_le_dec (bv_unsigned x) (shadow_of a + Z.of_nat (nshz a n))) as [R|R]].
  - apply MU. apply A_irwPureA.outside_appR; [exact Hx|]. cbn [outside]. split; [lia| exact I].
  - assert (EX : x = Mem.wa (bv_unsigned x)) by (unfold Mem.wa; symmetry; apply Z_to_bv_bv_unsigned).
    rewrite EX. exact (A_irwPureA.shz0_bothR m m' a n (bv_unsigned x) H H' HI ltac:(lia)).
  - apply MU. apply A_irwPureA.outside_appR; [exact Hx|]. cbn [outside]. split; [lia| exact I].
Qed.

(** WDW's window counters (U's ZiGetDictU.wdw_win): wnext <= whave, and a window when whave > 0 *)
Lemma wdw_winW : forall s, InflateIeq.WDW s ->
  0 <= is_wnext s <= is_whave s
  /\ (is_whave s <> 0 -> is_window_blk s <> None /\ is_whave s <= arr_len (is_window s)).
Proof.
  intros s (WB & _ & WH & WN & WE & WK).
  destruct (is_window_blk s) as [b|] eqn:EB.
  - destruct WK as (WL & WS).
    assert (WNH : is_wnext s <= is_whave s).
    { destruct (Z.eq_dec (is_wsize s) 0) as [Z0|Z0]; [lia|].
      destruct (Z_lt_le_dec (is_whave s) (is_wsize s)) as [Q|Q]; [specialize (WE Z0 Q); lia| lia]. }
    split; [lia|]. intros _. split; [discriminate| lia].
  - destruct WK as (WS & WL). split; [lia|]. intros H. lia.
Qed.

Section IgdwA.
Context {rc : runConstT}.
(** __asan_memcpy's footprint contract (arm 7's Callee hypothesis) *)
Hypothesis MCR : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.CalleeR6a.asan_memcpy_run6aR.

(** the wider sibling edition (A_igdwStmtGD, dp / lp above the image or inside dsl.c's statics band): the walk uses
    only lower bounds of dp / lp (0 < P, A_igdStmt2.AGD_RT_HI2 <= P), and both cases give AddrAU.d_fa_n <= P *)
Theorem igdw_okA2 : A_igdwStmtGD.inflateGetDictionary_stmtA2.
Proof.
  unfold A_igdwStmtGD.inflateGetDictionary_stmtA2, A_igdwStmt.IGDW_STACK_A.
  intros RNG m L HA F fc ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    lo pv dp lp dcap z ist junk jl SR PRE APT FP CARi DST DCR DP0 CLP LPA4 DPI0 LPI0 DPS LPS IAP LDP SLD SLL.
  (* AU: the placed AU statement has one more premise than the ASan one, lp mod 4 = 0 (named LPA4 here) *)
  assert (DPI : AddrAU.d_fa_n <= dp) by (clear - DPI0; destruct DPI0 as [H|[H _]]; lia).
  assert (LPI : AddrAU.d_fa_n <= lp) by (clear - LPI0; destruct LPI0 as [H|[H _]]; lia).
  clear DPI0 LPI0.
  hide DPS. hide LPS. hide LDP.
  destruct (A_irwPureA.rk_openA RNG m L HA pv z ist lo sp ra fc 80 ltac:(clear; lia) ltac:(reflexivity) SR PRE APT FP)
    as (s' & S & W & h0 & _ & _ & _ & SQR & SAt & GEO & FPA & WAP & _ & _ & _ & SZW & _ & _ & _ & _ & _ & _).
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zi.ZiSeqR.seqr_seq _ _ SQR) as SQ.   (* zlib 1.4: SEQr *)
  destruct PRE as (MI & RT & ST & _ & _ & _ & _ & _ & SZ0 & _ & FRM).
  destruct FP as (_ & _ & _ & _ & FPB).
  clear APT.
  assert (ESP : sp = wz (bv_unsigned sp)) by (symmetry; apply Z_to_bv_bv_unsigned).
  set (SP := bv_unsigned sp) in *. clearbody SP. subst sp.
  (* the frame's geometry *)
  pose proof GEO as (GLO & GSP16 & GSPH & GSPL & _ & _ & GPVM & GPVA & _ & GS0 & _ & _ & GSST & _ & _ & _).
  unfold Callee6a.AM_STK, HIGHMEM_LO in GLO, GSPL. unfold amem_rng, SHB, HIGHMEM_LO in GPVM.
  hide GPVA. hide GSST. hide GPVM. hide WAP.
  (* the representation's parts *)
  pose proof SAt as (ZSR & _ & SC & _ & _ & _ & WN & RG & BL & WRb & APt & IV & SH).
  pose proof ZSR as (ZS56 & ZS64 & ZS72 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _).
  pose proof SH as (SZP & SZS & SZWn).
  pose proof WRb as (WS & WW & _).
  pose proof APt as (_ & APW).
  pose proof IV as (_ & _ & SH47 & _ & _ & _ & WEQ & WIV & _).
  unfold ZiRepA.IS_SIZE_A, ISLayout.isl_SIZE in SH47, APW, SZS, WS.
  pose proof (ZiRepLawsA.SEQ_ids ist s' SQ) as (ESB & EWB & _).
  pose proof BL as (GS & GW).
  destruct GS as ([[pS AS] nS] & LS & ES & ESZ). cbn [fst snd ZRepA.hka_hdr ZRepA.HKA_FA] in ES, ESZ.
  unfold A_hookStmt.HOOK_HDR_A, ZiRepA.IS_SIZE_A, ISLayout.isl_SIZE in ES, ESZ.
  assert (LS' : L (is_self_blk ist) = Some (pS, AS, nS)) by (rewrite <- ESB; exact LS).
  pose proof RG as RG0. unfold ZiRepA.isk_rangesA in RG0.
  assert (RMD : HEAD <= is_mode s' <= SYNC) by tauto.
  assert (WBY : forall i, 0 <= i < arr_len (is_window s') -> 0 <= arr_get (is_window s') i < 256) by tauto.
  clear RG0. unfold HEAD, SYNC in RMD.
  (* the window counters, through the twin *)
  pose proof SQ as (E & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & ALW & _ & _ & _ & WIN & WDWi & _).
  assert (EWH : is_whave s' = is_whave ist) by (unfold InflateIeq.icoreq in E; injection E; intros; assumption).
  assert (EWN : is_wnext s' = is_wnext ist) by (unfold InflateIeq.icoreq in E; injection E; intros; assumption).
  assert (EWT : is_wbits s' = is_wbits ist) by (unfold InflateIeq.icoreq in E; injection E; intros; assumption).
  assert (EMD : is_mode s' = is_mode ist) by (unfold InflateIeq.icoreq in E; injection E; intros; assumption).
  clear E.
  destruct (wdw_winW ist WDWi) as (WNH & WLIVE).
  rewrite <- EWH, <- EWN in WNH.
  (* the window's length (CAR): none, or 2^8 .. 2^15 bytes *)
  destruct CARi as (_ & WCLi & WB15 & _ & (_ & WB8 & _)).
  assert (WLEN : (W = 0 /\ arr_len (is_window s') = 0)
                 \/ (W <> 0 /\ 8 <= is_wbits s' <= 15 /\ arr_len (is_window s') = 2 ^ is_wbits s')).
  { destruct (Z.eq_dec W 0) as [W0|W0].
    - left. split; [exact W0|]. rewrite ALW.
      assert (NB : is_window_blk ist = None) by (rewrite <- EWB; apply (proj1 WEQ); exact W0).
      destruct WDWi as (_ & _ & _ & _ & _ & WK). rewrite NB in WK. exact (proj2 WK).
    - right. split; [exact W0|].
      destruct (WIV W0) as (_ & WL & _).
      assert (NB : is_window_blk ist <> None) by (rewrite <- EWB; intros HN; apply W0; apply (proj2 WEQ); exact HN).
      assert (NZ : is_wbits ist <> 0) by (intros HZ; apply NB; exact (proj2 (proj2 (WCLi HZ)))).
      split; [| exact WL]. rewrite EWT. clear - NZ WB8 WB15. lia. }
  clear WB8 WB15 WCLi.
  assert (LN0 : 0 <= arr_len (is_window s') <= 32768 /\ arr_len (is_window s') mod 8 = 0
                /\ (W <> 0 -> 256 <= arr_len (is_window s'))).
  { destruct WLEN as [(W0 & E0) | (W0 & WBr & E0)]; rewrite E0.
    - split; [clear; lia|]. split; [reflexivity|]. intros NW. exfalso. exact (NW W0).
    - assert (P8 : 256 <= 2 ^ is_wbits s') by (change 256 with (2 ^ 8); apply Z.pow_le_mono_r; clear - WBr; lia).
      assert (P15 : 2 ^ is_wbits s' <= 32768) by (change 32768 with (2 ^ 15); apply Z.pow_le_mono_r; clear - WBr; lia).
      split; [clear - P8 P15; lia|]. split; [| intros _; exact P8].
      replace (is_wbits s') with (3 + (is_wbits s' - 3)) by (clear - WBr; lia).
      rewrite Z.pow_add_r by (clear - WBr; lia).
      change (2 ^ 3) with 8. rewrite Z.mul_comm. apply Z.mod_mul. clear; lia. }
  clear WLEN.
  destruct LN0 as (LN0 & LN8 & LN256).
  assert (WHL : is_whave s' <= arr_len (is_window s')).
  { rewrite EWH. destruct (Z.eq_dec (is_whave ist) 0) as [H0|H0]; [clear - H0 LN0; lia|].
    destruct (WLIVE H0) as (_ & HL). rewrite ALW. exact HL. }
  assert (WNZ : 0 < is_whave s' -> W <> 0).
  { intros HP W0. destruct (WLIVE ltac:(clear - HP EWH; lia)) as (NB & _). apply NB. rewrite <- EWB.
    apply (proj1 WEQ). exact W0. }
  assert (WHD : 0 <= is_whave s' <= dcap) by (clear - WNH WHL LN0 DCR; lia).
  (* the model *)
  assert (CK : Inflate.inflateStateCheck ist = false).
  { unfold Inflate.inflateStateCheck. rewrite <- EMD. unfold HEAD, SYNC. apply orb_false_iff.
    split; apply Z.ltb_ge; clear - RMD; lia. }
  set (dd := arr_slice_nat (is_window s') (is_wnext s') (Z.to_nat (is_whave s' - is_wnext s'))
             ++ arr_slice_nat (is_window s') 0 (Z.to_nat (is_wnext s'))).
  assert (GDM : InflateApi2.inflateGetDictionary_m ist = (Z_OK, dd)).
  { unfold InflateApi2.inflateGetDictionary_m. rewrite CK.
    destruct (Z.eqb_spec (is_whave ist) 0) as [H0|H0]; cbv iota.
    - unfold dd. replace (is_wnext s') with 0 by (clear - H0 EWH WNH; lia).
      replace (is_whave s' - 0) with 0 by (clear - H0 EWH; lia). reflexivity.
    - unfold dd, arr_slice. rewrite <- EWH, <- EWN. f_equal.
      f_equal; apply slice_extW; intros i Hi; symmetry; apply WIN; clear - Hi WNH EWH; lia. }
  assert (LDD : length dd = Z.to_nat (is_whave s')).
  { unfold dd. rewrite length_app, !arr_slice_nat_length. clear - WNH; lia. }
  assert (BDD : Forall (fun b => 0 <= b < 256) dd).
  { unfold dd. apply Forall_app. split; apply slice_bytesW; intros i Hi; apply WBY; clear - Hi WNH WHL; lia. }
  set (wbs := Stdio.to_bytes (arr_slice_nat (is_window s') 0 (Z.to_nat (arr_len (is_window s'))))).
  assert (EL : length wbs = Z.to_nat (arr_len (is_window s'))).
  { unfold wbs, Stdio.to_bytes. rewrite length_map, arr_slice_nat_length. reflexivity. }
  assert (LWB : Z.of_nat (length wbs) = arr_len (is_window s')) by (rewrite EL; clear - LN0; lia).
  assert (EDG : Stdio.to_bytes dd = A_igdStmt.agd_dict (is_whave s') (is_wnext s') wbs).
  { unfold dd, A_igdStmt.agd_dict, wbs, Stdio.to_bytes. rewrite map_app, skipn_map, !firstn_map. f_equal; f_equal.
    - rewrite slice_skipnW by (clear - WNH WHL; lia). rewrite slice_firstnW by (clear - WNH WHL; lia).
      f_equal. clear - WNH; lia.
    - rewrite slice_firstnW by (clear - WNH WHL; lia). reflexivity. }
  (* the window's block *)
  assert (WBK : W <> 0 -> exists bw pW AW nW, In bw (LibRepA.inf_blksA ist) /\ L bw = Some (pW, AW, nW)
                 /\ AW <= W /\ W + arr_len (is_window s') <= AW + nW).
  { intros W0. pose proof GW as GW'. unfold ZRepA.ogrant_atA in GW'.
    destruct (is_window_blk s') as [bw|] eqn:EBW; [| exfalso; exact (W0 GW')].
    destruct GW' as ([[pW AW] nW] & LW & EW1 & EW2). cbn [fst snd ZRepA.hka_hdr ZRepA.HKA_FA] in EW1, EW2.
    unfold A_hookStmt.HOOK_HDR_A in EW1, EW2.
    assert (EBI : is_window_blk ist = Some bw) by congruence.
    exists bw, pW, AW, nW. split; [unfold LibRepA.inf_blksA; rewrite EBI; cbn [LibRepA.oblkA]; right; left; reflexivity|].
    split; [exact LW|]. clear - EW1 EW2; lia. }
  (* the dictionary and dictLength against the z_stream, the state's block and the window's block *)
  assert (SCOV : forall a, S <= a < S + 7176 -> LibRepA.fp_blksA L (LibRepA.inf_blksA ist) a).
  { apply (fp_coverW L _ (is_self_blk ist) (pS, AS, nS) S 7176); [unfold LibRepA.inf_blksA; left; reflexivity| exact LS'
                                                                 | cbn [ab3_addr fst snd]; clear - ES; lia
                                                                 | cbn [ab3_addr ab3_size fst snd]; clear - ESZ; lia]. }
  assert (DPV : dp + dcap <= pv \/ pv + 112 <= dp).
  { apply (apart_ptW (LibRepA.fp_strmA pv)); [clear - DCR; lia| clear; lia
                                             | intros a Ha; exact (proj1 (IAP a (or_introl Ha)))|].
    intros a Ha. unfold LibRepA.fp_strmA. clear - Ha; lia. }
  assert (LPV : lp + 4 <= pv \/ pv + 112 <= lp).
  { apply (apart_ptW (LibRepA.fp_strmA pv)); [clear; lia| clear; lia
                                             | intros a Ha; exact (proj1 (IAP a (or_intror Ha)))|].
    intros a Ha. unfold LibRepA.fp_strmA. clear - Ha; lia. }
  assert (DPSb : dp + dcap <= S \/ S + 7176 <= dp)
    by (apply (apart_ptW (LibRepA.fp_blksA L (LibRepA.inf_blksA ist))); [clear - DCR; lia| clear; lia
                                                                      | intros a Ha; exact (proj2 (IAP a (or_introl Ha)))
                                                                      | exact SCOV]).
  assert (LPSb : lp + 4 <= S \/ S + 7176 <= lp)
    by (apply (apart_ptW (LibRepA.fp_blksA L (LibRepA.inf_blksA ist))); [clear; lia| clear; lia
                                                                      | intros a Ha; exact (proj2 (IAP a (or_intror Ha)))
                                                                      | exact SCOV]).
  assert (DPW : W <> 0 -> dp + dcap <= W \/ W + arr_len (is_window s') <= dp).
  { intros W0. destruct (WBK W0) as (bw & pW & AW & nW & INW & LW & B1 & B2). specialize (LN256 W0).
    apply (apart_ptW (LibRepA.fp_blksA L (LibRepA.inf_blksA ist))); [clear - DCR; lia| clear - LN256; lia
                                                                   | intros a Ha; exact (proj2 (IAP a (or_introl Ha)))|].
    apply (fp_coverW L _ bw (pW, AW, nW) W (arr_len (is_window s')) INW LW); cbn [ab3_addr ab3_size fst snd];
      clear - B1 B2; lia. }
  assert (LPW : W <> 0 -> lp + 4 <= W \/ W + arr_len (is_window s') <= lp).
  { intros W0. destruct (WBK W0) as (bw & pW & AW & nW & INW & LW & B1 & B2). specialize (LN256 W0).
    apply (apart_ptW (LibRepA.fp_blksA L (LibRepA.inf_blksA ist))); [clear; lia| clear - LN256; lia
                                                                   | intros a Ha; exact (proj2 (IAP a (or_intror Ha)))|].
    apply (fp_coverW L _ bw (pW, AW, nW) W (arr_len (is_window s')) INW LW); cbn [ab3_addr ab3_size fst snd];
      clear - B1 B2; lia. }
  hide DPV. hide LPV. hide DPSb. hide LPSb. hide DPW. hide LPW.
  (* the slices' placement *)
  destruct (SLD dp dcap (Z.le_refl _) (Z.le_refl _) ltac:(clear - DCR; lia)) as (_ & (DAM & _) & _ & _).
  destruct (SLL lp 4 (Z.le_refl _) (Z.le_refl _) ltac:(clear; lia)) as (ZLP & (LAM & _) & RGLP & WSLP).
  unfold amem_rng, SHB, HIGHMEM_LO in DAM, LAM. hide DAM. hide LAM.
  (* the live stream's cells (A_pureA.pure_openP's) and the window counters' *)
  assert (ZSH : rw_cells psegs m (pv + 56) [C8 (wz S); C8 (wz ZA0); C8 (wz ZF0)]).
  { apply (A_pureA.rw_cells_consP m (pv + 56) (pv + 64));
      [exact ZS56| | cbn [csize Z.of_nat Pos.of_succ_nat Pos.succ]; clear; lia].
    apply (A_pureA.rw_cells_consP m (pv + 64) (pv + 72));
      [exact ZS64| exact ZS72| cbn [csize Z.of_nat Pos.of_succ_nat Pos.succ]; clear; lia]. }
  pose proof (ISLayout.isl_strm _ _ _ _ _ _ _ SC) as C0. pose proof (ISLayout.isl_mode _ _ _ _ _ _ _ SC) as C8m.
  pose proof (ISLayout.isl_whave _ _ _ _ _ _ _ SC) as C64. pose proof (ISLayout.isl_wnext _ _ _ _ _ _ _ SC) as C68.
  pose proof (ISLayout.isl_window _ _ _ _ _ _ _ SC) as C72.
  cbn [ISLayout.q_strm ISLayout.q_window is_mode is_whave is_wnext iset_head] in C0, C8m, C64, C68, C72.
  rewrite Z.add_0_r in C0.
  assert (SMD : rw_cells psegs m S [C8 (wz pv); C4 (wz (is_mode s'))]).
  { apply (A_pureA.rw_cells_consP m S (S + 8));
      [eapply A_isyncKitA.cell_rw_C8I; [exact C0| exact WS| clear; lia| clear; lia]
      | eapply A_isyncKitA.cell_rw_C4I; [exact C8m| exact WS| clear; lia| clear; lia]
      | cbn [csize Z.of_nat Pos.of_succ_nat Pos.succ]; clear; lia]. }
  (* zlib 1.4: whave / wnext at S + 76 / S + 80, four pad bytes, the window pointer at S + 88: two cell groups *)
  assert (WC : rw_cells psegs m (S + 76) [C4 (wz (is_whave s')); C4 (wz (is_wnext s'))]).
  { apply (A_pureA.rw_cells_consP m (S + 76) (S + 80));
      [eapply A_isyncKitA.cell_rw_C4I; [exact C64| exact WS| clear; lia| clear; lia]
      | eapply A_isyncKitA.cell_rw_C4I; [exact C68| exact WS| clear; lia| clear; lia]
      | cbn [csize Z.of_nat Pos.of_succ_nat Pos.succ]; clear; lia]. }
  assert (WC2 : rw_cells psegs m (S + 88) [C8 (wz W)])
    by (eapply A_isyncKitA.cell_rw_C8I; [exact C72| exact WS| clear; lia| clear; lia]).
  assert (LIVE : A_leafStmt.alfA_live m pv S ZA0 ZF0 (is_mode s')).
  { unfold A_leafStmt.alfA_live. split; [exact ZSH|]. split; [exact SMD|]. split; [exact SZP|]. split; [exact SZS|].
    split; [cbn [ZRepA.hka_za ZRepA.HKA_FA]; unfold A_hookStmt.A_FA_ZALLOC; clear; lia|].
    split; [cbn [ZRepA.hka_zf ZRepA.HKA_FA]; unfold A_hookStmt.A_FA_ZFREE; clear; lia| clear - RMD; lia]. }
  clear ZSH SMD C0 C8m C64 C68 C72.
  (* the window, when it holds bytes *)
  assert (WINF : 0 < is_whave s' ->
     rw_cells psegs m W [CB (length wbs) wbs] /\ A_igdStmt2.agd_apart2 SP pv S W (Z.of_nat (length wbs))
     /\ shz0 psegs m W (Z.of_nat (length wbs)) /\ Callee6a.asan_win m W (Z.of_nat (length wbs))
     /\ rng RNG W (Z.of_nat (length wbs)) /\ CalleeF6a.win_shad_rng RNG W (Z.of_nat (length wbs))).
  { intros HP. pose proof (WNZ HP) as W0. rewrite LWB, EL. specialize (LN256 W0).
    destruct (WIV W0) as (_ & _ & W16 & WIH & WH47 & WAM).
    destruct (WBK W0) as (bw & pW & AW & nW & INW & LW & B1 & B2).
    pose proof (FPB bw (pW, AW, nW) INW LW) as KW. cbn [ab3_addr ab3_size fst snd] in KW.
    destruct (KW W (arr_len (is_window s')) ltac:(clear - B1; lia) ltac:(clear - B2; lia) ltac:(clear - LN256; lia))
      as (_ & AWW & RGW & WSW).
    split.
    { apply win_cellsW; [| exact (WW W0)| clear - LN0; lia| clear - WIH; lia| clear - WH47; lia].
      pose proof (WN W0) as WN0. unfold MemRel.cells in WN0. change Segs6a.s6a_segs with psegs in WN0. exact WN0. }
    split.
    { unfold A_igdStmt2.agd_apart2, A_igdStmt2.AGD_RT_HI2, Callee6a.AM_STK.
      pose proof (APW W0) as (AP1 & AP2). specialize (WAP W0). unhide WAP.
      unfold amem_rng, SHB, HIGHMEM_LO in WAM |- *.
      split; [clear - WIH; lia|]. split; [exact WAM|]. split; [clear - WIH; lia|].
      split; [clear - WAP GLO; lia|]. split; [clear - AP1; lia| clear - AP2; lia]. }
    split.
    { apply GlobShzA.shz0_of_shz8A; [clear - WIH; lia| clear - W16; Z.div_mod_to_equations; lia| exact LN8
                                    | clear - LN256; lia| exact (SZWn W0)]. }
    split; [exact AWW|]. split; [exact RGW| exact WSW]. }
  (* the dictionary's first whave bytes (the copies' target) and the rest *)
  assert (LJ : length junk = Z.to_nat dcap) by (destruct DST as ((WF & _) & _); cbn in WF; tauto).
  rewrite <- LJ in DST.
  destruct (A_igdF.cb_split2 m dp junk (Z.to_nat (is_whave s')) ltac:(clear - LJ WHD; lia) DST) as [DA DB].
  rewrite LJ in DB.
  replace (Z.to_nat dcap - Z.to_nat (is_whave s'))%nat with (Z.to_nat (dcap - is_whave s')) in DB by (clear - WHD; lia).
  rewrite Z2Nat.id in DB by (clear - WHD; lia).
  assert (DICTF : dp <> 0 -> 0 < is_whave s' ->
     rw_cells psegs m dp [CB (Z.to_nat (is_whave s')) (firstn (Z.to_nat (is_whave s')) junk)]
     /\ A_igdStmt2.agd_apart2 SP pv S dp (is_whave s')
     /\ (dp + is_whave s' <= W \/ W + Z.of_nat (length wbs) <= dp)
     /\ shz psegs m dp (is_whave s') /\ Callee6a.asan_win m dp (is_whave s') /\ rng RNG dp (is_whave s')
     /\ CalleeF6a.win_shad_rng RNG dp (is_whave s')).
  { intros _ HP. rewrite LWB. pose proof (WNZ HP) as W0.
    destruct (SLD dp (is_whave s') (Z.le_refl _) ltac:(clear - WHD; lia) HP) as (ZD & AWD & RGD & WSD).
    split; [exact DA|]. split.
    { unfold A_igdStmt2.agd_apart2, A_igdStmt2.AGD_RT_HI2, Callee6a.AM_STK.
      unhide DPS. unhide DPV. unhide DPSb. unhide DAM. unfold amem_rng, SHB, HIGHMEM_LO.
      split; [clear - DP0; lia|]. split; [clear - DAM WHD; lia|]. split; [clear - DPI; lia|].
      split; [clear - DPS GLO WHD; lia|]. split; [clear - DPV WHD; lia| clear - DPSb WHD; lia]. }
    split; [specialize (DPW W0); unhide DPW; clear - DPW WHD; lia|].
    split; [exact ZD|]. split; [exact AWD|]. split; [exact RGD| exact WSD]. }
  assert (LENF : lp <> 0 ->
     rw_cells psegs m lp [C4 (wz (bv_unsigned jl))] /\ shz psegs m lp 4 /\ lp mod 4 = 0 /\ A_igdStmt2.agd_apart2 SP pv S lp 4
     /\ (0 < is_whave s' -> lp + 4 <= W \/ W + Z.of_nat (length wbs) <= lp)
     /\ (lp + 4 <= dp \/ dp + is_whave s' <= lp)
     /\ rng RNG lp 4 /\ rng RNG (shadow_of lp) 1).
  { intros _. rewrite LWB, Z_to_bv_bv_unsigned.
    split; [exact CLP|]. split; [exact ZLP|]. split; [exact LPA4|]. split.
    { unfold A_igdStmt2.agd_apart2, A_igdStmt2.AGD_RT_HI2, Callee6a.AM_STK.
      unhide LPS. unhide LPV. unhide LPSb. unhide LAM. unfold amem_rng, SHB, HIGHMEM_LO.
      split; [clear - LPI; lia|]. split; [clear - LAM; lia|]. split; [clear - LPI; lia|].
      split; [clear - LPS GLO; lia|]. split; [clear - LPV; lia| clear - LPSb; lia]. }
    split; [intros HP; specialize (LPW (WNZ HP)); unhide LPW; clear - LPW; lia|].
    split; [unhide LDP; clear - LDP WHD; lia|]. split; [exact RGLP|].
    pose proof (A_pureA.wsr_shzP RNG lp 4 ltac:(clear - LPI; lia) ltac:(clear; lia) WSLP) as K.
    pose proof (nshz4W lp ltac:(clear - LPI; lia)) as N1.
    eapply rng_sub; [exact K| clear; lia| clear - N1; lia]. }
  (* the model's answer in the post *)
  rewrite GDM. cbv beta iota.
  (* the walk *)
  refine (A_igdF2.agdA2_ok MCR RNG F fc SP lo pv S dp lp _ m ZA0 ZF0 (is_mode s') (is_whave s') (is_wnext s') W
            (bv_unsigned jl) wbs (firstn (Z.to_nat (is_whave s')) junk)
            ra gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
            GEO FPA ST MI RT SZW LIVE WC WC2 WNH ltac:(rewrite LWB; exact WHL) ltac:(rewrite LWB; clear - LN0; lia)
            ltac:(clear - DAM DCR; unhide DAM; lia) ltac:(clear - LAM; unhide LAM; lia) WINF DICTF LENF _).
  intros m' c0 c1 c2 b1 b2 b3 b4 b5 b6 b7 c3 c4 c5 c6 MU WM MI' RT' ST' SZ' _ _ _ DC' LC'.
  clear WINF DICTF LENF.
  (* the write set without __asan_memcpy's stack-window shadow (zero before and after) *)
  destruct (A_rkKitA.shStkF 80 SP ltac:(clear; lia) ltac:(reflexivity) GSP16 ltac:(clear - GSPL; lia) GSPH)
    as (NSH & ESH & SHL & _).
  assert (SZa : shz0 psegs m (SP - 80 - 4096) 4096) by (unfold stk_shz0, Callee6a.AM_STK in SZW; exact SZW).
  assert (SZb : shz0 psegs m' (SP - 80 - 4096) 4096) by (unfold stk_shz0, Callee6a.AM_STK in SZ'; exact SZ').
  assert (MUb : munch [(SP - 80 - 4096, SP); (dp, dp + is_whave s'); (lp, lp + 4)] m m').
  { apply (munch_drop_shW _ m m' (SP - 80 - 4096) 4096); [| exact SZa| exact SZb| clear - SHL; lia].
    eapply munch_weaken; [| exact MU]. intros x Hx. apply A_isyncKitA.outside_appI in Hx as [Hx1 Hx2].
    rewrite NSH in Hx2. unfold Callee6a.AM_STK. rewrite ESH. cbn [outside] in Hx1, Hx2 |- *.
    destruct Hx1 as (H1 & H2 & H3 & _). destruct Hx2 as (H4 & _). repeat split; try exact I; assumption. }
  clear MU SZa SZb.
  assert (BANDW : forall y, SHB <= y < HIGHMEM_LO ->
                    outside [(SP - 80 - 4096, SP); (dp, dp + is_whave s'); (lp, lp + 4)] y).
  { intros y Hy. unfold SHB, HIGHMEM_LO in Hy. cbn [outside]. unhide DAM. unhide LAM.
    clear - Hy GSPL DAM LAM WHD. repeat split; try exact I; lia. }
  cbv beta. unfold A_irwStmt.zi_retA.
  exists c0, c1, c2, b1, b2, b3, b4, b5, b6, b7, c3, c4, c5, c6, fc, m'.
  rewrite (MState.unsigned_lit SP) by (clear - GSPL GSPH; lia).
  split; [reflexivity|]. split; [exact FRM|]. split; [unfold Z_OK; clear; lia|].
  split.
  { eapply munch_weaken; [| exact MUb]. intros x Hx. apply A_isyncKitA.outside_appI in Hx as [Hx1 Hx2].
    cbn [outside] in Hx1, Hx2 |- *. destruct Hx1 as (Hd & Hl & _). destruct Hx2 as (Hs & _).
    clear - Hd Hl Hs GLO WHD. repeat split; try exact I; lia. }
  split; [exact WM|]. split; [exact MI'|]. split; [exact RT'|]. split; [exact ST'|].
  split.
  { unfold stk_shz0, Callee6a.AM_STK. unfold stk_shz0, Callee6a.AM_STK in SZ0.
    exact (A_u32.shz0_munch psegs _ m m' (SP - (80 + 4096)) (80 + 4096) ltac:(clear - GSPL; lia)
             ltac:(clear - GSPH; lia) ltac:(clear; lia) BANDW SZ0 MUb). }
  cbv beta. rewrite Z.eqb_refl.
  assert (DL : zlength dd = is_whave s') by (unfold zlength; rewrite LDD; clear - WHD; lia).
  rewrite DL.
  split.
  { (* the stream kept at its witnesses *)
    unfold ZiRepA.srep_infA, ZiRepA.srep_infA_hz, ZiRepA.srep_infA_x_hz.
    exists s'. split; [exact SQR|]. exists S, W, h0.
    pose proof (A_pureA.shkeepP _ m m' MUb BANDW) as SHK.
    apply (ZiRepLawsA.srep_infA_at_keep m m' L HA pv z s' S W h0 SAt).
    - intros x Hx. apply (A_pureA.munch_atP _ m m' x MUb); [unhide GPVM; clear - Hx GPVM; lia|].
      cbn [outside]. unhide GPVA. unhide DPV. unhide LPV. clear - Hx GPVA DPV LPV GLO WHD.
      repeat split; try exact I; lia.
    - intros x Hx. unfold ZiRepA.IS_SIZE_A, ISLayout.isl_SIZE in Hx.
      apply (A_pureA.munch_atP _ m m' x MUb); [clear - Hx GS0 SH47; lia|].
      cbn [outside]. unhide GSST. unhide DPSb. unhide LPSb. clear - Hx GSST DPSb LPSb GLO WHD.
      repeat split; try exact I; lia.
    - intros W0 x Hx. destruct (WIV W0) as (_ & _ & _ & WIH & WH47 & _).
      apply (A_pureA.munch_atP _ m m' x MUb); [clear - Hx WIH WH47; lia|].
      specialize (WAP W0). specialize (DPW W0). specialize (LPW W0). unhide WAP. unhide DPW. unhide LPW.
      cbn [outside]. clear - Hx WAP DPW LPW GLO WHD. repeat split; try exact I; lia.
    - intros a Ha. apply SHK. unhide GPVM. clear - Ha GPVM. lia.
    - intros a Ha. unfold ZiRepA.IS_SIZE_A, ISLayout.isl_SIZE in Ha. apply SHK. clear - Ha GS0 SH47. lia.
    - intros W0 a Ha. destruct (WIV W0) as (_ & _ & _ & WIH & WH47 & _). apply SHK. clear - Ha WIH WH47. lia. }
  split; [exact (LC' ltac:(clear - LPI; lia))|].
  split; [clear - WHD; lia|]. split; [exact BDD|].
  exists (skipn (Z.to_nat (is_whave s')) junk). rewrite LDD.
  apply rw_CB_joinW.
  - destruct (Z.eq_dec (is_whave s') 0) as [H0|H0].
    + assert (EB : Stdio.to_bytes dd = []).
      { unfold dd. replace (is_wnext s') with 0 by (clear - H0 WNH; lia). rewrite H0. reflexivity. }
      rewrite EB, H0. apply rw_CB0W. unhide DAM. clear - DAM DP0 DCR. lia.
    + rewrite EDG. exact (DC' ltac:(clear - DP0; lia) ltac:(clear - H0 WHD; lia)).
  - rewrite Z2Nat.id by (clear - WHD; lia). eapply rw_cells_transport; [exact DB | exact MUb | exact WM |].
    cbn [disjoint_from cells_size csize]. rewrite ?Nat.add_0_r. rewrite Z2Nat.id by (clear - WHD; lia).
    unhide DPS. unhide LDP. clear - DPS LDP GLO WHD. repeat split; lia.
Qed.

(** the old edition, for the rows that cite it (its dp / lp premise is the left disjunct) *)
Theorem igdw_okA : A_igdwStmt.inflateGetDictionary_stmtA.
Proof. exact (A_igdwStmtGD.inflateGetDictionary_stmtA2_to igdw_okA2). Qed.

End IgdwA.
